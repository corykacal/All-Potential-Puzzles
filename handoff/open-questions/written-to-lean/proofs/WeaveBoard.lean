-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairBoard
/-!
A board with two rows of bars, one bar per state of a puzzle in each row, and a post at every pair
of states that are different and not joined by a move. Posts stand between the two rows, and on the
full board inside each row as well. In both rows some bar stays on. The player switches one bar at
a time. The home of a state is the setting in which both rows show only this state.

Distances and numbers of shortest plays.
* `full_distance`: with posts inside the rows the homes of two states at distance d are exactly 4d
  changes apart, in every graph. `full_connected`: a play exists exactly when a walk does.
* `full_number`: without triangles there are 6^d shortest plays for every shortest walk.
  `full_plays` lists them: each edge of the walk in one of its six `orders`.
* `board_number`: with posts between the rows alone, two states at distance d, at least 2, have
  twice as many shortest plays, of 2d+2 changes, as shortest walks. `board_plays` lists them.
* `board_number_one`: two neighbors have exactly six shortest plays, of 4 changes.
* `trail_number`: on finitely many states the number of walks of a given length exists, so the
  numbers above do. `Number.unique`: no two numbers fit.

The full board of a graph without triangles, loops and parallel edges.
* `place_station`: the station of v is its home alone. `corridor_seven`: every edge has a corridor
  of exactly seven settings. `weave_moves`: a move stays in one corridor or joins it to the home of
  one of its two ends. There are no other settings and no other moves.
* `weave_exact`: the board is an exact machine for the graph, so every play is a walk and every
  walk can be played, from every setting.

Any puzzle, also with loops and parallel moves.
* `every_puzzle`: put new states on the moves, at least one on every move and at least three on
  every loop. The full board of the new graph is an exact machine for the old puzzle.
  `cut_exact` says this for every choice that leaves no triangle, loop or parallel moves.
* `cut_price`, `cut_price_crossing`: with m new states on every move the homes of two old states at
  distance d are 4(m+1)d changes apart on the full board, and 2(m+1)d+2 on the board with posts
  between the rows alone if they are different. `one_each`: 8d and 4d+2 for one new state.
* `cut_bars`: p states and q moves then need p+qm bars in each row.

`Board`, `Hop` and `diag` are those of PairBoard.lean, where the price 2d+2 is proved. `Walk`,
`Least` and `Exact` are those of PairGates.lean. A play is given by the list of the bars that move,
in order. A bar goes on if it was off and off if it was on, so the list fixes all settings.
`Number P n` says that exactly n things satisfy P.

Not covered: the shape of the space of settings, which is Theorem 3 of the note, and the sentence
of Theorem 4 that this space collapses to the graph. Nothing is said about real bars and posts.
See research/bars/weave_board.md.
-/

namespace WeaveBoard

open PairGates

universe u v

/-! ## Counting -/

section
variable {α : Type u} {β : Type v} {P : α → Prop} {n m : Nat}

/-- Exactly `n` things satisfy `P`. They can be listed without repetition. -/
def Number (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ P x

theorem length_le {l w : List α} (h : l.Nodup) : (∀ x, x ∈ l → x ∈ w) → l.length ≤ w.length := by
  induction l generalizing w with
  | nil => intro _; exact Nat.zero_le _
  | cons a l ih =>
    intro sub
    obtain ⟨na,nl⟩ := List.nodup_cons.mp h
    obtain ⟨p,q,e⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    have := @ih (p ++ q) nl (by
      intro x hx
      have := sub x (List.mem_cons_of_mem _ hx)
      rw [e,List.mem_append,List.mem_cons] at this
      rw [List.mem_append]
      rcases this with h | h | h
      · exact Or.inl h
      · rw [h] at hx; exact absurd hx na
      · exact Or.inr h)
    rw [List.length_append] at this
    rw [e,List.length_append,List.length_cons,List.length_cons]
    omega

/-- A list that is no longer than a list of different members of it has no other members. -/
theorem full_list {l w : List α} (h : l.Nodup) (sub : ∀ x, x ∈ l → x ∈ w)
    (le : w.length ≤ l.length) : ∀ x, x ∈ w → x ∈ l := by
  intro x hx
  refine Classical.byContradiction fun n => ?_
  have := @length_le α (x :: l) w (List.nodup_cons.mpr ⟨n,h⟩) (by
    intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · rw [e]; exact hx
    · exact sub y hy)
  rw [List.length_cons] at this
  omega

/-- The number is unique. -/
theorem Number.unique (a : Number P n) (b : Number P m) : n = m := by
  obtain ⟨l,nl,ll,hl⟩ := a
  obtain ⟨k,nk,lk,hk⟩ := b
  rw [← ll,← lk]
  exact Nat.le_antisymm (length_le nl fun x h => (hk x).mpr ((hl x).mp h))
    (length_le nk fun x h => (hl x).mpr ((hk x).mp h))

theorem Number.congr {Q : α → Prop} (a : Number P n) (h : ∀ x, P x ↔ Q x) : Number Q n := by
  obtain ⟨l,nl,ll,hl⟩ := a
  exact ⟨l,nl,ll,fun x => (hl x).trans (h x)⟩

theorem nodup_bind {l : List α} {f : α → List β} (nl : l.Nodup)
    (each : ∀ a, a ∈ l → (f a).Nodup)
    (one : ∀ a b x, a ∈ l → b ∈ l → x ∈ f a → x ∈ f b → a = b) : (l.bind f).Nodup := by
  refine List.pairwise_bind.mpr ⟨each,?_⟩
  refine List.Pairwise.imp_of_mem ?_ nl
  intro a b ha hb ne x hx y hy e
  subst e
  exact ne (one a b x ha hb hx hy)

theorem length_bind {l : List α} {f : α → List β} {k : Nat} (each : ∀ a, a ∈ l → (f a).length = k) :
    (l.bind f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.bind_cons,List.length_append,each a (List.mem_cons_self _ _),
      ih fun b hb => each b (List.mem_cons_of_mem _ hb),List.length_cons,Nat.succ_mul]
    omega

/-- If each of `n` things comes with `k` others and no two share one then these are `n * k`. -/
theorem Number.bind {f : α → List β} {k : Nat} (a : Number P n)
    (each : ∀ a, P a → (f a).Nodup ∧ (f a).length = k)
    (one : ∀ a b x, P a → P b → x ∈ f a → x ∈ f b → a = b) :
    Number (fun x => ∃ a, P a ∧ x ∈ f a) (n * k) := by
  obtain ⟨l,nl,ll,hl⟩ := a
  refine ⟨l.bind f,nodup_bind nl (fun a h => (each a ((hl a).mp h)).1)
    (fun a b x h h' => one a b x ((hl a).mp h) ((hl b).mp h')),?_,?_⟩
  · rw [length_bind fun a h => (each a ((hl a).mp h)).2,ll]
  · intro x
    rw [List.mem_bind]
    exact exists_congr fun a => and_congr_left fun _ => hl a

end

/-! ## Walks with their vertices -/

section
variable {V : Type u} {G : V → V → Prop} {i j x y z : V} {n m k : Nat} {p q : List V}

/-- A walk in the graph. The list holds the vertices after the first one. -/
inductive Trail (G : V → V → Prop) : V → List V → V → Prop where
  | stay (x) : Trail G x [] x
  | step {x y z p} : G x y → Trail G y p z → Trail G x (y :: p) z

theorem hop_trail : Hop G x y n ↔ ∃ p, Trail G x p y ∧ p.length = n := by
  constructor
  · intro h
    induction h with
    | stay => exact ⟨[],.stay _,rfl⟩
    | step e _ ih =>
      obtain ⟨p,a,len⟩ := ih
      exact ⟨_ :: p,.step e a,by rw [List.length_cons,len]⟩
  · intro ⟨p,h,len⟩
    subst len
    induction h with
    | stay => exact .stay _
    | step e _ ih => exact .step e ih

theorem Trail.hop (h : Trail G x p y) : Hop G x y p.length := hop_trail.mpr ⟨p,h,rfl⟩

/-- In a graph on finitely many vertices the walks of a given length have a number. -/
theorem trail_number (all : List V) (full : ∀ x, x ∈ all) (d : Nat) (x j : V) :
    ∃ c, Number (fun p => Trail G x p j ∧ p.length = d) c := by
  have lists : ∀ d, ∃ l : List (List V), ∀ p : List V, p.length = d → p ∈ l := by
    intro d
    induction d with
    | zero =>
      exact ⟨[[]],fun p h => by rw [List.length_eq_zero.mp h]; exact List.mem_cons_self _ _⟩
    | succ d ih =>
      obtain ⟨l,hl⟩ := ih
      refine ⟨all.bind fun v => l.map fun p => v :: p,?_⟩
      intro p h
      cases p with
      | nil => cases h
      | cons v p =>
        exact List.mem_bind.mpr ⟨v,full v,List.mem_map.mpr ⟨p,hl p (Nat.succ.inj h),rfl⟩⟩
  have pick : ∀ (l : List (List V)) (P : List V → Prop),
      ∃ k : List (List V), k.Nodup ∧ ∀ p, p ∈ k ↔ p ∈ l ∧ P p := by
    intro l P
    induction l with
    | nil => exact ⟨[],List.nodup_nil,fun p => by simp⟩
    | cons a l ih =>
      obtain ⟨k,nk,hk⟩ := ih
      by_cases h : P a ∧ a ∉ k
      · refine ⟨a :: k,List.nodup_cons.mpr ⟨h.2,nk⟩,?_⟩
        intro p
        rw [List.mem_cons,List.mem_cons,hk]
        constructor
        · rintro (e | h')
          · rw [e]; exact ⟨Or.inl rfl,h.1⟩
          · exact ⟨Or.inr h'.1,h'.2⟩
        · rintro ⟨e | h',hp⟩
          · exact Or.inl e
          · exact Or.inr ⟨h',hp⟩
      · refine ⟨k,nk,?_⟩
        intro p
        rw [List.mem_cons]
        constructor
        · intro h'; exact ⟨Or.inr ((hk p).mp h').1,((hk p).mp h').2⟩
        · rintro ⟨e | h',hp⟩
          · subst e
            exact Classical.byContradiction fun n => h ⟨hp,n⟩
          · exact (hk p).mpr ⟨h',hp⟩
  obtain ⟨l,hl⟩ := lists d
  obtain ⟨k,nk,hk⟩ := pick l fun p => Trail G x p j ∧ p.length = d
  exact ⟨k.length,k,nk,rfl,fun p => (hk p).trans ⟨fun h => h.2,fun h => ⟨hl p h.2,h⟩⟩⟩

/-- The first vertex of a shortest walk is one step closer. -/
theorem least_step (l : Least (Hop G x j) (n+1)) (e : G x y) (h : Hop G y j n) :
    Least (Hop G y j) n :=
  ⟨h,fun m k => by have := l.2 (m+1) (.step e k); omega⟩

theorem least_zero : Least (Hop G x j) 0 ↔ x = j := by
  constructor
  · intro h; cases h.1; rfl
  · intro e; subst e; exact ⟨.stay _,fun _ _ => Nat.zero_le _⟩

/-! ## The board with posts inside the rows as well -/

variable {s t : Bool × V → Bool}

/-- The board of `Board` with a post at every missing move inside each row as well. Two bars of
one row are on together only if their vertices are equal or adjacent. -/
def FullBoard (G : V → V → Prop) (s : Bool × V → Bool) : Prop :=
  Board G s ∧ ∀ b x y, s (b,x) = true → s (b,y) = true → x = y ∨ G x y

/-- In all, any two bars that are on are equal or adjacent, in whichever rows they are. -/
theorem full_near (sym : ∀ x y, G x y → G y x) (h : FullBoard G s) {b c : Bool}
    (hx : s (b,x) = true) (hy : s (c,y) = true) : x = y ∨ G x y := by
  by_cases e : c = b
  · subst e; exact h.2 _ _ _ hx hy
  · have : c = !b := by cases b <;> cases c <;> simp_all
    subst this
    exact (board_near sym h.1 hx hy).elim (fun e => Or.inl e.symm) (fun e => Or.inr (sym _ _ e))

theorem full_of (some : ∀ b, ∃ x, s (b,x) = true)
    (near : ∀ b c x y, s (b,x) = true → s (c,y) = true → x = y ∨ G x y) : FullBoard G s :=
  ⟨⟨some,fun _ _ => near _ _ _ _⟩,fun _ _ _ => near _ _ _ _⟩

theorem flip_on {V : Type u} {s t : V → Bool} {l : V} (f : Flip l s t) (off : s l = false) :
    t l = true := by
  have := f.1
  rw [off] at this
  cases h : t l with
  | false => exact absurd h this
  | true => rfl

theorem flip_off {V : Type u} {s t : V → Bool} {l : V} (f : Flip l s t) (on : s l = true) :
    t l = false := by
  have := f.1
  rw [on] at this
  cases h : t l with
  | true => exact absurd h this
  | false => rfl

theorem flip_next {V : Type u} {s t t' : V → Bool} {l : V} (f : Flip l s t) (g : Flip l s t') :
    t = t' := by
  funext v
  by_cases e : v = l
  · subst e
    have a := f.1
    have b := g.1
    cases h : s v <;> cases h1 : t v <;> cases h2 : t' v <;> simp_all
  · rw [f.2 v e,g.2 v e]

/-- Switching a bar of row `b` on extends the reach of this row by at most one. -/
theorem full_add (ok : FullBoard G s) (at' : FullBoard G t) {b : Bool}
    (f : Flip (b,x) s t) (off : s (b,x) = false) (h : Within G i s b k) :
    Within G i t b (k+1) := by
  intro y hy
  by_cases e : y = x
  · subst e
    obtain ⟨z,hz⟩ := ok.1.1 b
    have ne : (b,z) ≠ (b,y) := by
      intro e
      rw [e,off] at hz
      cases hz
    have on : t (b,z) = true := by rw [f.2 _ ne]; exact hz
    obtain ⟨n,le,a⟩ := h z hz
    rcases at'.2 b z y on hy with e | e
    · subst e; exact ⟨n,by omega,a⟩
    · exact ⟨n+1,by omega,a.join (.step e (.stay _))⟩
  · rw [f.2 _ (fun h => e (congrArg Prod.snd h))] at hy
    obtain ⟨n,le,a⟩ := h y hy
    exact ⟨n,by omega,a⟩

theorem full_sub {b c : Bool} (f : Flip (b,x) s t) (on : s (b,x) = true) (h : Within G i s c k) :
    Within G i t c k := by
  intro y hy
  by_cases e : (c,y) = (b,x)
  · rw [e,flip_off f on] at hy; cases hy
  · rw [f.2 _ e] at hy; exact h y hy

theorem full_rest {b c : Bool} (f : Flip (b,x) s t) (ne : c ≠ b) (h : Within G i s c k) :
    Within G i t c k := by
  intro y hy
  rw [f.2 _ (fun e => ne (congrArg Prod.fst e))] at hy
  exact h y hy

/-- In a play with `a b` bars of row `b` switched on and `d b` switched off each row gets at most
`a b` farther from any vertex, and at most `d b` farther on the way back. -/
theorem full_levels {w : List (Bool × V)} (h : Walk (bits (FullBoard G)) s w t) :
    ∃ a d : Bool → Nat, a false + a true + (d false + d true) = w.length ∧
      (∀ b i k, Within G i s b k → Within G i t b (k + a b)) ∧
      (∀ b j k, Within G j t b k → Within G j s b (k + d b)) := by
  induction h with
  | stay => exact ⟨fun _ => 0,fun _ => 0,rfl,fun _ _ _ h => h,fun _ _ _ h => h⟩
  | @move s r t l w c _ ih =>
    obtain ⟨a,d,len,fw,bw⟩ := ih
    obtain ⟨as,ar,f⟩ := c
    obtain ⟨b,x⟩ := l
    have up : ∀ (a : Bool → Nat), (if false = b then a false + 1 else a false) +
        (if true = b then a true + 1 else a true) = a false + a true + 1 := by
      intro a; cases b <;> simp <;> omega
    cases off : s (b,x) with
    | false =>
      refine ⟨fun c => if c = b then a c + 1 else a c,d,?_,?_,?_⟩
      · rw [List.length_cons]; dsimp only; rw [up]; omega
      · intro c i k h
        by_cases e : c = b
        · subst e
          have := fw c i (k+1) (full_add as ar f off h)
          dsimp only; rw [if_pos rfl]
          rwa [show k+1+a c = k+(a c+1) by omega] at this
        · dsimp only; rw [if_neg e]
          exact fw c i k (full_rest f e h)
      · intro c j k h
        exact full_sub f.back (flip_on f off) (bw c j k h)
    | true =>
      refine ⟨a,fun c => if c = b then d c + 1 else d c,?_,?_,?_⟩
      · rw [List.length_cons]; dsimp only; rw [up]; omega
      · intro c i k h
        exact fw c i k (full_sub f off h)
      · intro c j k h
        by_cases e : c = b
        · subst e
          dsimp only; rw [if_pos rfl]
          exact full_add ar as f.back (flip_off f off) (bw c j k h)
        · dsimp only; rw [if_neg e]
          exact full_rest f.back e (bw c j k h)

variable [DecidableEq V]

theorem diag_on {b : Bool} : diag i (b,x) = true ↔ x = i := decide_eq_true_iff _

theorem within_diag (i : V) (b : Bool) : Within G i (diag i) b 0 := by
  intro x hx
  rw [diag_on] at hx
  subst hx
  exact ⟨0,Nat.le_refl _,.stay _⟩

/-- **Lower bound.** With posts inside the rows a play between two vertices costs at least four
changes for each edge of some walk. This holds in every graph. -/
theorem full_lower (sym : ∀ x y, G x y → G y x) {w : List (Bool × V)}
    (h : Walk (bits (FullBoard G)) (diag i) w (diag j)) : ∃ n, Hop G i j n ∧ 4*n ≤ w.length := by
  obtain ⟨a,d,len,fw,bw⟩ := full_levels h
  have f : ∀ b, ∃ n, n ≤ a b ∧ Hop G i j n := by
    intro b
    obtain ⟨n,le,p⟩ := fw b i 0 (within_diag i b) j (diag_on.mpr rfl)
    exact ⟨n,by omega,p⟩
  have g : ∀ b, ∃ n, n ≤ d b ∧ Hop G i j n := by
    intro b
    obtain ⟨n,le,p⟩ := bw b j 0 (within_diag j b) i (diag_on.mpr rfl)
    exact ⟨n,by omega,p.back sym⟩
  have best : ∀ m, (∃ n, n ≤ m ∧ Hop G i j n) → ∀ m', (∃ n, n ≤ m' ∧ Hop G i j n) →
      ∃ n, n ≤ m ∧ n ≤ m' ∧ Hop G i j n := by
    intro m ⟨n,le,p⟩ m' ⟨n',le',p'⟩
    by_cases c : n ≤ n'
    · exact ⟨n,le,by omega,p⟩
    · exact ⟨n',by omega,le',p'⟩
  obtain ⟨n1,a1,b1,p1⟩ := best _ (f false) _ (f true)
  obtain ⟨n2,a2,b2,p2⟩ := best _ (g false) _ (g true)
  obtain ⟨n,c1,c2,p⟩ := best _ ⟨n1,Nat.le_refl _,p1⟩ _ ⟨n2,Nat.le_refl _,p2⟩
  exact ⟨n,p,by omega⟩

end

section
variable {V : Type u} {G : V → V → Prop} {i j x y z a b' : V} {n m k : Nat}
variable {s t : Bool × V → Bool} {b c : Bool} {p q : Nat} [DecidableEq V]

/-! ## Settings over one edge -/

/-- A row on its way from `u` to `v`: only `u` at 0, both at 1, only `v` at 2. -/
def row (u v : V) (p : Nat) (x : V) : Bool :=
  (decide (x = u) && decide (p ≤ 1)) || (decide (x = v) && decide (1 ≤ p))

/-- Row `b` is at `p` and the other row at `q` on the way from `u` to `v`. -/
def over (b : Bool) (u v : V) (p q : Nat) : Bool × V → Bool :=
  fun l => row u v (if l.1 = b then p else q) l.2

theorem row_on {u v : V} : row u v p x = true ↔ (x = u ∧ p ≤ 1) ∨ (x = v ∧ 1 ≤ p) := by
  simp [row]

theorem over_same {u v : V} : over b u v p q (b,x) = row u v p x := by simp [over]

theorem over_other {u v : V} : over b u v p q (!b,x) = row u v q x := by
  cases b <;> simp [over]

theorem over_swap (b : Bool) (u v : V) (p q : Nat) : over b u v p q = over (!b) u v q p := by
  funext l
  obtain ⟨c,x⟩ := l
  cases b <;> cases c <;> rfl

theorem over_low (b : Bool) (u v : V) : over b u v 0 0 = diag u := by
  funext l
  obtain ⟨c,x⟩ := l
  simp [over,row,diag]

theorem over_high (b : Bool) (u v : V) : over b u v 2 2 = diag v := by
  funext l
  obtain ⟨c,x⟩ := l
  simp [over,row,diag]

theorem over_on {u v : V} (h : over b u v p q (c,x) = true) : x = u ∨ x = v := by
  have := row_on.mp h
  rcases this with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem row_some (u v : V) (p : Nat) : ∃ x, row u v p x = true := by
  by_cases h : p ≤ 1
  · exact ⟨u,row_on.mpr (Or.inl ⟨rfl,h⟩)⟩
  · exact ⟨v,row_on.mpr (Or.inr ⟨rfl,by omega⟩)⟩

theorem over_full (sym : ∀ x y, G x y → G y x) {u v : V} (e : G u v) (b : Bool) (p q : Nat) :
    FullBoard G (over b u v p q) := by
  refine full_of (fun c => row_some u v (if c = b then p else q)) ?_
  intro c d x y hx hy
  rcases over_on hx with h | h <;> rcases over_on hy with k | k <;> rw [h,k]
  · exact Or.inl rfl
  · exact Or.inr e
  · exact Or.inr (sym _ _ e)
  · exact Or.inl rfl

theorem diag_full (v : V) : FullBoard G (diag v) :=
  full_of (fun _ => ⟨v,diag_on.mpr rfl⟩) fun _ _ _ _ hx hy =>
    Or.inl ((diag_on.mp hx).trans (diag_on.mp hy).symm)

/-- The bar that moves when a row goes up from `p`. -/
def bar (u v : V) (p : Nat) : V := if p = 0 then v else u

theorem row_up {u v : V} (ne : u ≠ v) (hp : p < 2) :
    row u v (p+1) (bar u v p) ≠ row u v p (bar u v p) ∧
      ∀ x, x ≠ bar u v p → row u v (p+1) x = row u v p x := by
  have : p = 0 ∨ p = 1 := by omega
  rcases this with h | h <;> subst h
  · refine ⟨by simp [row,bar,Ne.symm ne],?_⟩
    intro x hx
    have hx : x ≠ v := hx
    simp [row,hx]
  · refine ⟨by simp [row,bar,ne],?_⟩
    intro x hx
    have hx : x ≠ u := hx
    simp [row,hx]

theorem over_up {u v : V} (ne : u ≠ v) (b : Bool) (hp : p < 2) :
    Flip (b,bar u v p) (over b u v p q) (over b u v (p+1) q) := by
  obtain ⟨h1,h2⟩ := row_up ne hp
  refine ⟨by rw [over_same,over_same]; exact h1,?_⟩
  intro l hl
  obtain ⟨c,x⟩ := l
  by_cases e : c = b
  · subst e
    rw [over_same,over_same]
    exact h2 x fun e => hl (by rw [e])
  · simp [over,e]

theorem over_up' {u v : V} (ne : u ≠ v) (b : Bool) (hq : q < 2) :
    Flip (!b,bar u v q) (over b u v p q) (over b u v p (q+1)) := by
  rw [over_swap b u v p q,over_swap b u v p (q+1)]
  exact over_up ne (!b) hq

theorem over_move (sym : ∀ x y, G x y → G y x) {u v : V} (e : G u v) (ne : u ≠ v) (b : Bool)
    (hp : p < 2) :
    (bits (FullBoard G)).change (over b u v p q) (b,bar u v p) (over b u v (p+1) q) :=
  ⟨over_full sym e _ _ _,over_full sym e _ _ _,over_up ne b hp⟩

theorem over_move' (sym : ∀ x y, G x y → G y x) {u v : V} (e : G u v) (ne : u ≠ v) (b : Bool)
    (hq : q < 2) :
    (bits (FullBoard G)).change (over b u v p q) (!b,bar u v q) (over b u v p (q+1)) :=
  ⟨over_full sym e _ _ _,over_full sym e _ _ _,over_up' ne b hq⟩

/-- The six orders of the four changes of one edge. In each row the new bar goes in before the
old one goes out. -/
def orders (u v : V) : List (List (Bool × V)) :=
  [false,true].bind fun b => [[(b,v),(b,u),(!b,v),(!b,u)],[(b,v),(!b,v),(b,u),(!b,u)],
    [(b,v),(!b,v),(!b,u),(b,u)]]

omit [DecidableEq V] in
theorem mem_orders {u v : V} {w : List (Bool × V)} : w ∈ orders u v ↔
    ∃ b, w = [(b,v),(b,u),(!b,v),(!b,u)] ∨ w = [(b,v),(!b,v),(b,u),(!b,u)] ∨
      w = [(b,v),(!b,v),(!b,u),(b,u)] := by
  simp [orders,or_assoc]

omit [DecidableEq V] in
theorem orders_length {u v : V} {w : List (Bool × V)} (h : w ∈ orders u v) : w.length = 4 := by
  obtain ⟨b,h | h | h⟩ := mem_orders.mp h <;> rw [h] <;> rfl

omit [DecidableEq V] in
theorem orders_head {u v v' : V} {w : List (Bool × V)} (h : w ∈ orders u v)
    (h' : w ∈ orders u v') : v = v' := by
  obtain ⟨b,h⟩ := mem_orders.mp h
  obtain ⟨b',h'⟩ := mem_orders.mp h'
  have a : w.head? = some (b,v) := by rcases h with h | h | h <;> rw [h] <;> rfl
  have a' : w.head? = some (b',v') := by rcases h' with h | h | h <;> rw [h] <;> rfl
  rw [a] at a'
  exact congrArg Prod.snd (Option.some.inj a')

omit [DecidableEq V] in
theorem orders_nodup {u v : V} (ne : u ≠ v) : (orders u v).Nodup := by
  simp [orders,List.nodup_cons,ne,Ne.symm ne]

omit [DecidableEq V] in
theorem orders_number (u v : V) : (orders u v).length = 6 := rfl

theorem orders_walk (sym : ∀ x y, G x y → G y x) {u v : V} (e : G u v) (ne : u ≠ v)
    {w : List (Bool × V)} (h : w ∈ orders u v) :
    Walk (bits (FullBoard G)) (diag u) w (diag v) := by
  obtain ⟨b,h⟩ := mem_orders.mp h
  rw [← over_low b u v,← over_high b u v]
  rcases h with h | h | h <;> rw [h]
  · exact .move (over_move sym e ne b (p := 0) (by omega))
      (.move (over_move sym e ne b (p := 1) (by omega))
        (.move (over_move' sym e ne b (q := 0) (by omega))
          (.move (over_move' sym e ne b (q := 1) (by omega)) (.stay _))))
  · exact .move (over_move sym e ne b (p := 0) (by omega))
      (.move (over_move' sym e ne b (q := 0) (by omega))
        (.move (over_move sym e ne b (p := 1) (by omega))
          (.move (over_move' sym e ne b (q := 1) (by omega)) (.stay _))))
  · exact .move (over_move sym e ne b (p := 0) (by omega))
      (.move (over_move' sym e ne b (q := 0) (by omega))
        (.move (over_move' sym e ne b (q := 1) (by omega))
          (.move (over_move sym e ne b (p := 1) (by omega)) (.stay _))))

/-- **Upper bound.** A walk with `n` edges costs at most `4n` changes. -/
theorem full_upper (sym : ∀ x y, G x y → G y x) (h : Hop G i j n) :
    ∃ w, Walk (bits (FullBoard G)) (diag i) w (diag j) ∧ w.length ≤ 4*n := by
  induction h with
  | stay => exact ⟨[],.stay _,Nat.zero_le _⟩
  | @step x y z n e _ ih =>
    obtain ⟨w,a,le⟩ := ih
    by_cases ne : x = y
    · subst ne; exact ⟨w,a,by omega⟩
    · have h : [(false,y),(false,x),(true,y),(true,x)] ∈ orders x y :=
        mem_orders.mpr ⟨false,Or.inl rfl⟩
      refine ⟨_,(orders_walk sym e ne h).join a,?_⟩
      rw [List.length_append,orders_length h]
      omega

/-- **The price with posts inside the rows.** In every graph the least number of changes between
two vertices at distance `n` is `4n`. -/
theorem full_distance (sym : ∀ x y, G x y → G y x) (i j : V) (N : Nat) :
    Least (fun k => ∃ w, Walk (bits (FullBoard G)) (diag i) w (diag j) ∧ w.length = k) N ↔
      ∃ n, Least (Hop G i j) n ∧ N = 4*n := by
  constructor
  · intro ⟨⟨w,a,len⟩,low⟩
    obtain ⟨n,h,le⟩ := full_lower sym a
    have up : ∀ m, Hop G i j m → N ≤ 4*m := by
      intro m hm
      obtain ⟨w',a',le'⟩ := full_upper sym hm
      exact Nat.le_trans (low _ ⟨w',a',rfl⟩) le'
    have := up n h
    exact ⟨n,⟨h,fun m hm => by have := up m hm; omega⟩,by omega⟩
  · intro ⟨n,⟨h,low⟩,e⟩
    subst e
    have bound : ∀ w, Walk (bits (FullBoard G)) (diag i) w (diag j) → 4*n ≤ w.length := by
      intro w a
      obtain ⟨m,hm,le⟩ := full_lower sym a
      have := low m hm
      omega
    constructor
    · obtain ⟨w,a,le⟩ := full_upper sym h
      exact ⟨w,a,Nat.le_antisymm le (bound w a)⟩
    · intro k ⟨w,a,len⟩
      rw [← len]; exact bound w a

/-- The board connects two vertices exactly when the graph does. -/
theorem full_connected (sym : ∀ x y, G x y → G y x) (i j : V) :
    (∃ w, Walk (bits (FullBoard G)) (diag i) w (diag j)) ↔ ∃ n, Hop G i j n :=
  ⟨fun ⟨_,h⟩ => let ⟨n,a,_⟩ := full_lower sym h; ⟨n,a⟩,
    fun ⟨_,h⟩ => let ⟨w,a,_⟩ := full_upper sym h; ⟨w,a⟩⟩

/-! ## Without triangles every setting lies over an edge -/

/-- No three vertices are joined pairwise and no vertex is joined to itself. -/
def NoTriangle (G : V → V → Prop) : Prop := ∀ x y z, G x y → G y z → G x z → False

omit [DecidableEq V] in
theorem NoTriangle.ne (free : NoTriangle G) (e : G x y) : x ≠ y := by
  intro h; subst h; exact free _ _ _ e e e

/-- A bar that is switched at a setting over an edge, away from both homes, belongs to one of the
two ends of the edge. -/
theorem over_stays (sym : ∀ x y, G x y → G y x) (free : NoTriangle G) {u v : V} (e : G u v)
    (away : 1 ≤ p + q ∧ p + q ≤ 3) (hp : p ≤ 2) (hq : q ≤ 2)
    (at' : FullBoard G t) (f : Flip (c,x) (over b u v p q) t) : x = u ∨ x = v := by
  refine Classical.byContradiction fun no => ?_
  have hu : x ≠ u := fun e => no (Or.inl e)
  have hv : x ≠ v := fun e => no (Or.inr e)
  have on : t (c,x) = true := flip_on f (by
    cases h : over b u v p q (c,x) with
    | false => rfl
    | true => exact absurd (over_on h) no)
  have keep : ∀ d y, x ≠ y → over b u v p q (d,y) = true → t (d,y) = true := by
    intro d y ne h
    rw [f.2 _ (fun e => ne (congrArg Prod.snd e).symm)]; exact h
  have a : ∃ d, over b u v p q (d,u) = true := by
    by_cases h : p ≤ 1
    · exact ⟨b,by rw [over_same]; exact row_on.mpr (Or.inl ⟨rfl,h⟩)⟩
    · exact ⟨!b,by rw [over_other]; exact row_on.mpr (Or.inl ⟨rfl,by omega⟩)⟩
  have b' : ∃ d, over b u v p q (d,v) = true := by
    by_cases h : 1 ≤ p
    · exact ⟨b,by rw [over_same]; exact row_on.mpr (Or.inr ⟨rfl,h⟩)⟩
    · exact ⟨!b,by rw [over_other]; exact row_on.mpr (Or.inr ⟨rfl,by omega⟩)⟩
  obtain ⟨d,hd⟩ := a
  obtain ⟨d',hd'⟩ := b'
  have g1 := (full_near sym at' on (keep d u hu hd)).resolve_left hu
  have g2 := (full_near sym at' on (keep d' v hv hd')).resolve_left hv
  exact free _ _ _ g1 e g2

/-- A change of row `b` over an edge moves the row one place up or down. -/
theorem row_change {u v : V} (ne : u ≠ v) (hp : p ≤ 2) {r : V → Bool} (some : ∃ y, r y = true)
    (hx : x = u ∨ x = v) (f : Flip x (row u v p) r) :
    (p < 2 ∧ x = bar u v p ∧ r = row u v (p+1)) ∨
      (1 ≤ p ∧ x = bar u v (p-1) ∧ r = row u v (p-1)) := by
  have up : p < 2 → x = bar u v p → r = row u v (p+1) := fun h e =>
    flip_next f (e ▸ row_up ne h)
  have down : 1 ≤ p → x = bar u v (p-1) → r = row u v (p-1) := by
    intro h e
    have g := row_up (p := p-1) ne (by omega)
    rw [Nat.sub_add_cancel h] at g
    exact flip_next f (e ▸ Flip.back g)
  have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases this with h | h | h <;> subst h
  · rcases hx with e | e
    · exfalso
      obtain ⟨y,hy⟩ := some
      subst e
      have off := flip_off f (row_on.mpr (Or.inl ⟨rfl,by omega⟩))
      by_cases h : y = x
      · rw [h,off] at hy; cases hy
      · rw [f.2 _ h,row_on] at hy
        rcases hy with h' | h'
        · exact h h'.1
        · omega
    · exact Or.inl ⟨by omega,e,up (by omega) e⟩
  · rcases hx with e | e
    · exact Or.inl ⟨by omega,e,up (by omega) e⟩
    · exact Or.inr ⟨by omega,e,down (by omega) e⟩
  · rcases hx with e | e
    · exact Or.inr ⟨by omega,e,down (by omega) e⟩
    · exfalso
      obtain ⟨y,hy⟩ := some
      subst e
      have off := flip_off f (row_on.mpr (Or.inr ⟨rfl,by omega⟩))
      by_cases h : y = x
      · rw [h,off] at hy; cases hy
      · rw [f.2 _ h,row_on] at hy
        rcases hy with h' | h'
        · omega
        · exact h h'.1

theorem over_change_same {u v : V} (ne : u ≠ v) (hp : p ≤ 2) (at' : FullBoard G t)
    (hx : x = u ∨ x = v) (f : Flip (b,x) (over b u v p q) t) :
    (p < 2 ∧ x = bar u v p ∧ t = over b u v (p+1) q) ∨
      (1 ≤ p ∧ x = bar u v (p-1) ∧ t = over b u v (p-1) q) := by
  have g : Flip x (row u v p) (fun y => t (b,y)) := by
    refine ⟨?_,?_⟩
    · have := f.1; rwa [over_same] at this
    · intro y hy
      have := f.2 (b,y) (fun e => hy (congrArg Prod.snd e))
      rwa [over_same] at this
  have whole : ∀ p', (fun y => t (b,y)) = row u v p' → t = over b u v p' q := by
    intro p' h
    funext l
    obtain ⟨c,y⟩ := l
    by_cases e : c = b
    · subst e; rw [over_same]; exact congrFun h y
    · rw [f.2 _ (fun h => e (congrArg Prod.fst h))]; simp [over,e]
  rcases row_change ne hp (at'.1.1 b) hx g with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact Or.inl ⟨h1,h2,whole _ h3⟩
  · exact Or.inr ⟨h1,h2,whole _ h3⟩

/-- Every change at a setting over an edge, away from both homes, leads to a setting over the
same edge. One of the two rows moves one place up or down. -/
theorem over_change (sym : ∀ x y, G x y → G y x) (free : NoTriangle G) {u v : V} (e : G u v)
    (away : 1 ≤ p + q ∧ p + q ≤ 3) (hp : p ≤ 2) (hq : q ≤ 2)
    (at' : FullBoard G t) (f : Flip (c,x) (over b u v p q) t) :
    (p < 2 ∧ (c,x) = (b,bar u v p) ∧ t = over b u v (p+1) q) ∨
    (q < 2 ∧ (c,x) = (!b,bar u v q) ∧ t = over b u v p (q+1)) ∨
    (1 ≤ p ∧ t = over b u v (p-1) q) ∨ (1 ≤ q ∧ t = over b u v p (q-1)) := by
  have hx := over_stays sym free e away hp hq at' f
  by_cases h : c = b
  · subst h
    rcases over_change_same (free.ne e) hp at' hx f with ⟨h1,h2,h3⟩ | ⟨h1,_,h3⟩
    · exact Or.inl ⟨h1,by rw [h2],h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1,h3⟩))
  · have : c = !b := by cases b <;> cases c <;> simp_all
    subst this
    rw [over_swap] at f
    rcases over_change_same (free.ne e) hq at' hx f with ⟨h1,h2,h3⟩ | ⟨h1,_,h3⟩
    · exact Or.inr (Or.inl ⟨h1,by rw [h2],by rw [over_swap]; exact h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1,by rw [over_swap]; exact h3⟩))

/-- The first change from a home puts in a neighbor in one of the two rows. -/
theorem home_change {u : V}
    (at' : FullBoard G t) (f : Flip (c,x) (diag u) t) :
    G u x ∧ u ≠ x ∧ t = over c u x 1 0 := by
  have ne : u ≠ x := by
    intro e
    subst e
    obtain ⟨y,hy⟩ := at'.1.1 c
    have off := flip_off f (diag_on.mpr rfl)
    by_cases h : y = u
    · rw [h,off] at hy; cases hy
    · rw [f.2 _ (fun e => h (congrArg Prod.snd e)),diag_on] at hy; exact h hy
  have on : t (c,x) = true := flip_on f (by
    cases h : diag u (c,x) with
    | false => rfl
    | true => exact absurd (diag_on.mp h).symm ne)
  have old : t (c,u) = true := by
    rw [f.2 _ (fun e => ne (congrArg Prod.snd e)),diag_on]
  refine ⟨(at'.2 c u x old on).resolve_left ne,ne,?_⟩
  have g := over_up (p := 0) (q := 0) ne c (by omega)
  rw [over_low] at g
  exact flip_next f g

end

section
variable {V : Type u} {G : V → V → Prop} {i j x y z : V} {n m k : Nat}
variable {s t : Bool × V → Bool} {b c : Bool} {p q : Nat} [DecidableEq V]

theorem walk_nil {S L : Type _} {B : Rule S L} {s t : S} (h : Walk B s [] t) : s = t := by
  cases h; rfl

theorem walk_cons {S L : Type _} {B : Rule S L} {s t : S} {l : L} {w : List L}
    (h : Walk B s (l :: w) t) : ∃ r, B.change s l r ∧ Walk B r w t := by
  cases h with
  | move c h => exact ⟨_,c,h⟩

/-! ## All shortest plays with posts inside the rows -/

/-- From a setting over an edge the play pays at least for the way to one of the two homes and
for the walk from there. -/
theorem over_lower (sym : ∀ x y, G x y → G y x) (free : NoTriangle G) {u v : V} (e : G u v)
    (b : Bool) {w : List (Bool × V)} : ∀ {p q}, p ≤ 2 → q ≤ 2 →
    Walk (bits (FullBoard G)) (over b u v p q) w (diag j) →
    (∃ m, Hop G u j m ∧ p + q + 4*m ≤ w.length) ∨
      ∃ m, Hop G v j m ∧ 4 + 4*m ≤ w.length + (p + q) := by
  induction w with
  | nil =>
    intro p q hp hq h
    have ne := free.ne e
    rcases Nat.eq_zero_or_pos (p+q) with z | pos
    · have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      rw [over_low] at h
      obtain ⟨m,hm,le⟩ := full_lower sym h
      exact Or.inl ⟨m,hm,by omega⟩
    · rcases Nat.lt_or_ge (p+q) 4 with lt | ge
      · exfalso
        have key : ∀ b p q, 1 ≤ p → q ≤ 1 → over b u v p q = diag j → False := by
          intro b p q h1 h2 h
          have a : over b u v p q (b,v) = true := by
            rw [over_same]; exact row_on.mpr (Or.inr ⟨rfl,h1⟩)
          have a' : over b u v p q (!b,u) = true := by
            rw [over_other]; exact row_on.mpr (Or.inl ⟨rfl,h2⟩)
          rw [h,diag_on] at a a'
          exact ne (a'.trans a.symm)
        have h := walk_nil h
        by_cases c : 1 ≤ p ∧ q ≤ 1
        · exact key b p q c.1 c.2 h
        · rw [over_swap] at h
          exact key (!b) q p (by omega) (by omega) h
      · have hp : p = 2 := by omega
        have hq : q = 2 := by omega
        subst hp; subst hq
        rw [over_high] at h
        obtain ⟨m,hm,le⟩ := full_lower sym h
        exact Or.inr ⟨m,hm,by omega⟩
  | cons l w ih =>
    intro p q hp hq h
    by_cases low : p + q = 0
    · have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      rw [over_low] at h
      obtain ⟨m,hm,le⟩ := full_lower sym h
      exact Or.inl ⟨m,hm,by omega⟩
    by_cases high : p + q = 4
    · have hp : p = 2 := by omega
      have hq : q = 2 := by omega
      subst hp; subst hq
      rw [over_high] at h
      obtain ⟨m,hm,le⟩ := full_lower sym h
      exact Or.inr ⟨m,hm,by omega⟩
    obtain ⟨r,c,h⟩ := walk_cons h
    · rw [List.length_cons]
      rcases over_change sym free e ⟨by omega,by omega⟩ hp hq c.2.1 c.2.2 with
        ⟨a,_,h'⟩ | ⟨a,_,h'⟩ | ⟨a,h'⟩ | ⟨a,h'⟩ <;> rw [h'] at h
      · rcases ih (by omega) (by omega) h with ⟨m,hm,le⟩ | ⟨m,hm,le⟩
        · exact Or.inl ⟨m,hm,by omega⟩
        · exact Or.inr ⟨m,hm,by omega⟩
      · rcases ih (by omega) (by omega) h with ⟨m,hm,le⟩ | ⟨m,hm,le⟩
        · exact Or.inl ⟨m,hm,by omega⟩
        · exact Or.inr ⟨m,hm,by omega⟩
      · rcases ih (by omega) (by omega) h with ⟨m,hm,le⟩ | ⟨m,hm,le⟩
        · exact Or.inl ⟨m,hm,by omega⟩
        · exact Or.inr ⟨m,hm,by omega⟩
      · rcases ih (by omega) (by omega) h with ⟨m,hm,le⟩ | ⟨m,hm,le⟩
        · exact Or.inl ⟨m,hm,by omega⟩
        · exact Or.inr ⟨m,hm,by omega⟩

/-- A play without spare changes never turns back inside an edge. -/
theorem over_forward (sym : ∀ x y, G x y → G y x) (free : NoTriangle G) {u v : V} (e : G u v)
    (hu : Least (Hop G u j) (n+1)) (b : Bool) {w : List (Bool × V)} (away : 1 ≤ p + q ∧ p + q ≤ 3)
    (hp : p ≤ 2) (hq : q ≤ 2) (h : Walk (bits (FullBoard G)) (over b u v p q) w (diag j))
    (len : w.length + (p + q) = 4*n + 4) :
    (p < 2 ∧ ∃ w', w = (b,bar u v p) :: w' ∧
      Walk (bits (FullBoard G)) (over b u v (p+1) q) w' (diag j)) ∨
    (q < 2 ∧ ∃ w', w = (!b,bar u v q) :: w' ∧
      Walk (bits (FullBoard G)) (over b u v p (q+1)) w' (diag j)) := by
  have hv : ∀ m, Hop G v j m → n ≤ m := fun m h => by have := hu.2 _ (.step e h); omega
  have back : ∀ p' q' w', p' ≤ 2 → q' ≤ 2 → p' + q' + 1 = p + q → w'.length + 1 = w.length →
      Walk (bits (FullBoard G)) (over b u v p' q') w' (diag j) → False := by
    intro p' q' w' h1 h2 h3 h4 h
    rcases over_lower sym free e b h1 h2 h with ⟨m,hm,le⟩ | ⟨m,hm,le⟩
    · have := hu.2 m hm; omega
    · have := hv m hm; omega
  cases w with
  | nil => rw [List.length_nil] at len; omega
  | cons l w =>
    obtain ⟨r,c,g⟩ := walk_cons h
    obtain ⟨c',x⟩ := l
    rcases over_change sym free e away hp hq c.2.1 c.2.2 with
      ⟨a,h1,h'⟩ | ⟨a,h1,h'⟩ | ⟨a,h'⟩ | ⟨a,h'⟩
    · rw [h'] at g; rw [h1]; exact Or.inl ⟨a,w,rfl,g⟩
    · rw [h'] at g; rw [h1]; exact Or.inr ⟨a,w,rfl,g⟩
    · rw [h'] at g; exact (back _ _ w (by omega) hq (by omega) rfl g).elim
    · rw [h'] at g; exact (back _ _ w hp (by omega) (by omega) rfl g).elim

/-- A play without spare changes starts with one of the six orders of one edge of a shortest
walk. -/
theorem full_first (sym : ∀ x y, G x y → G y x) (free : NoTriangle G)
    (hi : Least (Hop G i j) (n+1)) {w : List (Bool × V)}
    (h : Walk (bits (FullBoard G)) (diag i) w (diag j)) (len : w.length = 4*(n+1)) :
    ∃ v o r, G i v ∧ Least (Hop G v j) n ∧ o ∈ orders i v ∧ w = o ++ r ∧
      Walk (bits (FullBoard G)) (diag v) r (diag j) ∧ r.length = 4*n := by
  cases w with
  | nil => rw [List.length_nil] at len; omega
  | cons l w =>
    obtain ⟨r,c,h⟩ := walk_cons h
    obtain ⟨b,v⟩ := l
    obtain ⟨e,_,h'⟩ := home_change c.2.1 c.2.2
    subst h'
    rw [List.length_cons] at len
    have done : ∀ r, Walk (bits (FullBoard G)) (over b i v 2 2) r (diag j) → r.length = 4*n →
        Least (Hop G v j) n ∧ Walk (bits (FullBoard G)) (diag v) r (diag j) := by
      intro r h hr
      rw [over_high] at h
      obtain ⟨m,hm,le⟩ := full_lower sym h
      have := hi.2 _ (.step e hm)
      have : m = n := by omega
      subst this
      exact ⟨least_step hi e hm,h⟩
    have step := fun {p q w} a hp hq h len =>
      @over_forward V G j n p q _ sym free i v e hi b w a hp hq h len
    rcases step ⟨by omega,by omega⟩ (by omega) (by omega) h (by omega) with
      ⟨_,w1,e1,h1⟩ | ⟨_,w1,e1,h1⟩
    · subst e1
      rw [List.length_cons] at len
      rcases step ⟨by omega,by omega⟩ (by omega) (by omega) h1 (by omega) with
        ⟨a,_⟩ | ⟨_,w2,e2,h2⟩
      · omega
      subst e2
      rw [List.length_cons] at len
      rcases step ⟨by omega,by omega⟩ (by omega) (by omega) h2 (by omega) with
        ⟨a,_⟩ | ⟨_,w3,e3,h3⟩
      · omega
      subst e3
      rw [List.length_cons] at len
      obtain ⟨l,h3⟩ := done w3 h3 (by omega)
      exact ⟨v,[(b,v),(b,i),(!b,v),(!b,i)],w3,e,l,mem_orders.mpr ⟨b,Or.inl rfl⟩,rfl,h3,by omega⟩
    · subst e1
      rw [List.length_cons] at len
      rcases step ⟨by omega,by omega⟩ (by omega) (by omega) h1 (by omega) with
        ⟨_,w2,e2,h2⟩ | ⟨_,w2,e2,h2⟩
      · subst e2
        rw [List.length_cons] at len
        rcases step ⟨by omega,by omega⟩ (by omega) (by omega) h2 (by omega) with
          ⟨a,_⟩ | ⟨_,w3,e3,h3⟩
        · omega
        subst e3
        rw [List.length_cons] at len
        obtain ⟨l,h3⟩ := done w3 h3 (by omega)
        exact ⟨v,[(b,v),(!b,v),(b,i),(!b,i)],w3,e,l,mem_orders.mpr ⟨b,Or.inr (Or.inl rfl)⟩,rfl,
          h3,by omega⟩
      · subst e2
        rw [List.length_cons] at len
        rcases step ⟨by omega,by omega⟩ (by omega) (by omega) h2 (by omega) with
          ⟨_,w3,e3,h3⟩ | ⟨a,_⟩
        · subst e3
          rw [List.length_cons] at len
          obtain ⟨l,h3⟩ := done w3 h3 (by omega)
          exact ⟨v,[(b,v),(!b,v),(!b,i),(b,i)],w3,e,l,mem_orders.mpr ⟨b,Or.inr (Or.inr rfl)⟩,rfl,
            h3,by omega⟩
        · omega

/-- The plays that follow a walk edge by edge, with each of the six orders for every edge. -/
def weaves : V → List V → List (List (Bool × V))
  | _, [] => [[]]
  | u, v :: p => (orders u v).bind fun o => (weaves v p).map fun r => o ++ r

omit [DecidableEq V] in
theorem mem_weaves {u v : V} {p : List V} {w : List (Bool × V)} :
    w ∈ weaves u (v :: p) ↔ ∃ o, o ∈ orders u v ∧ ∃ r, r ∈ weaves v p ∧ o ++ r = w := by
  simp only [weaves,List.mem_bind,List.mem_map]

omit [DecidableEq V] in
theorem weaves_length {u : V} {p : List V} : (weaves u p).length = 6^p.length := by
  induction p generalizing u with
  | nil => rfl
  | cons v p ih =>
    rw [weaves,length_bind (k := 6^p.length) fun o _ => by rw [List.length_map,ih],orders_number,
      List.length_cons,Nat.pow_succ,Nat.mul_comm]

omit [DecidableEq V] in
theorem weaves_nodup (free : NoTriangle G) {u : V} {p : List V} (h : Trail G u p j) :
    (weaves u p).Nodup := by
  induction h with
  | stay => simp [weaves]
  | @step x y _ p e _ ih =>
    refine nodup_bind (orders_nodup (free.ne e)) ?_ ?_
    · intro o _
      refine List.pairwise_map.mpr (List.Pairwise.imp ?_ ih)
      intro a b ne h
      exact ne (List.append_cancel_left h)
    · intro o o' w ho ho' hw hw'
      obtain ⟨r,_,e⟩ := List.mem_map.mp hw
      obtain ⟨r',_,e'⟩ := List.mem_map.mp hw'
      exact (List.append_inj (e.trans e'.symm)
        ((orders_length ho).trans (orders_length ho').symm)).1

omit [DecidableEq V] in
/-- A play of this kind shows the walk that it follows. -/
theorem weaves_one {p p' : List V} {w : List (Bool × V)} : ∀ {u}, p.length = p'.length →
    w ∈ weaves u p → w ∈ weaves u p' → p = p' := by
  induction p generalizing p' w with
  | nil =>
    intro u h _ _
    exact (List.length_eq_zero.mp h.symm).symm
  | cons v p ih =>
    intro u h a a'
    cases p' with
    | nil => cases h
    | cons v' p' =>
      obtain ⟨o,ho,r,hr,e⟩ := mem_weaves.mp a
      obtain ⟨o',ho',r',hr',e'⟩ := mem_weaves.mp a'
      obtain ⟨e1,e2⟩ := List.append_inj (e.trans e'.symm)
        ((orders_length ho).trans (orders_length ho').symm)
      subst e1; subst e2
      have := orders_head ho ho'
      subst this
      rw [ih (Nat.succ.inj h) hr hr']

/-- Every walk is played by these plays, with four changes for each edge. -/
theorem weaves_walk (sym : ∀ x y, G x y → G y x) (free : NoTriangle G) {p : List V}
    (h : Trail G i p j) {w : List (Bool × V)} (hw : w ∈ weaves i p) :
    Walk (bits (FullBoard G)) (diag i) w (diag j) ∧ w.length = 4*p.length := by
  induction h generalizing w with
  | stay =>
    simp only [weaves,List.mem_singleton] at hw
    subst hw; exact ⟨.stay _,rfl⟩
  | @step x y z p e _ ih =>
    obtain ⟨o,ho,r,hr,e'⟩ := mem_weaves.mp hw
    obtain ⟨h1,h2⟩ := ih hr
    subst e'
    exact ⟨(orders_walk sym e (free.ne e) ho).join h1,
      by rw [List.length_append,orders_length ho,h2,List.length_cons]; omega⟩

/-- Without triangles the shortest plays are exactly the plays that follow a shortest walk edge
by edge, each edge in one of its six orders. -/
theorem full_plays (sym : ∀ x y, G x y → G y x) (free : NoTriangle G)
    (hi : Least (Hop G i j) n) (w : List (Bool × V)) :
    Walk (bits (FullBoard G)) (diag i) w (diag j) ∧ w.length = 4*n ↔
      ∃ p, (Trail G i p j ∧ p.length = n) ∧ w ∈ weaves i p := by
  constructor
  · intro ⟨h,len⟩
    induction n generalizing i w with
    | zero =>
      have := least_zero.mp hi
      subst this
      rw [List.length_eq_zero.mp len]
      exact ⟨[],⟨.stay _,rfl⟩,List.mem_cons_self _ _⟩
    | succ n ih =>
      obtain ⟨v,o,r,e,hv,ho,hw,hr,lr⟩ := full_first sym free hi h len
      obtain ⟨p,⟨a,lp⟩,hp⟩ := ih hv r hr lr
      exact ⟨v :: p,⟨.step e a,by rw [List.length_cons,lp]⟩,mem_weaves.mpr ⟨o,ho,r,hp,hw.symm⟩⟩
  · intro ⟨p,⟨a,lp⟩,hp⟩
    rw [← lp]; exact weaves_walk sym free a hp

/-- **The number of shortest plays with posts inside the rows.** In a graph without triangles
there are `6^n` for every shortest walk, for two vertices at distance `n`. -/
theorem full_number (sym : ∀ x y, G x y → G y x) (free : NoTriangle G)
    (hi : Least (Hop G i j) n) {c : Nat} (walks : Number (fun p => Trail G i p j ∧ p.length = n) c) :
    Number (fun w => Walk (bits (FullBoard G)) (diag i) w (diag j) ∧ w.length = 4*n) (c * 6^n) := by
  refine (walks.bind (f := weaves i) (k := 6^n) ?_ ?_).congr fun w => (full_plays sym free hi w).symm
  · intro p ⟨a,lp⟩
    exact ⟨weaves_nodup free a,by rw [weaves_length,lp]⟩
  · intro p p' w ⟨_,lp⟩ ⟨_,lp'⟩ h h'
    exact weaves_one (lp.trans lp'.symm) h h'

end

section
variable {V : Type u} {G : V → V → Prop} {i j x y z : V} {n m k : Nat}
variable {s t : Bool × V → Bool} {b c : Bool} [DecidableEq V]

/-! ## All shortest plays on the crossing board -/

/-- The number of bars that a play switches on and off, seen from its end. Either both rows
already show `j`, or some bar that is on is closer to `j` than the number of bars that are still
switched on. -/
theorem board_count (sym : ∀ x y, G x y → G y x) {w : List (Bool × V)} :
    ∀ {s}, Walk (bits (Board G)) s w (diag j) → ∃ a d, a + d = w.length ∧ Level G j s d ∧
      ((∀ b, s (b,j) = true) ∨ ∃ b x n, s (b,x) = true ∧ Hop G x j n ∧ n + 1 ≤ a) := by
  induction w with
  | nil =>
    intro s h
    have := walk_nil h
    subst this
    exact ⟨0,0,rfl,level_diag j,Or.inl fun b => diag_on.mpr rfl⟩
  | cons l w ih =>
    intro s h
    obtain ⟨r,⟨as,ar,f⟩,h⟩ := walk_cons h
    obtain ⟨a,d,len,lev,near⟩ := ih h
    obtain ⟨b,x⟩ := l
    cases off : s (b,x) with
    | false =>
      refine ⟨a+1,d,by rw [List.length_cons]; omega,level_sub f.back (flip_on f off) lev,?_⟩
      obtain ⟨z,hz⟩ := as.1 (!b)
      have hz' : r (!b,z) = true := by
        rw [f.2 _ (fun e => by cases b <;> cases congrArg Prod.fst e)]; exact hz
      rcases near with both | ⟨c,y,n,hy,hop,le⟩
      · have := both (!b)
        rw [f.2 _ (fun e => by cases b <;> cases congrArg Prod.fst e)] at this
        exact Or.inr ⟨!b,j,0,this,.stay _,by omega⟩
      · by_cases e : (c,y) = (b,x)
        · cases e
          rcases board_near sym ar hy hz' with e | e
          · subst e; exact Or.inr ⟨!b,z,n,hz,hop,by omega⟩
          · exact Or.inr ⟨!b,z,n+1,hz,.step e hop,by omega⟩
        · rw [f.2 _ e] at hy
          exact Or.inr ⟨c,y,n,hy,hop,by omega⟩
    | true =>
      refine ⟨a,d+1,by rw [List.length_cons]; omega,level_add sym as f.back (flip_off f off) lev,?_⟩
      have sub : ∀ l, r l = true → s l = true := by
        intro l hl
        by_cases e : l = (b,x)
        · rw [e]; exact off
        · rwa [f.2 _ e] at hl
      rcases near with both | ⟨c,y,n,hy,hop,le⟩
      · exact Or.inl fun b => sub _ (both b)
      · exact Or.inr ⟨c,y,n,sub _ hy,hop,le⟩

/-- No walk from `x` to `j` is shorter than `m`. -/
def Far (G : V → V → Prop) (j x : V) (m : Nat) : Prop := ∀ n, Hop G x j n → m ≤ n

omit [DecidableEq V] in
theorem Far.next (h : Far G j x (m+1)) (e : G x y) : Far G j y m :=
  fun n k => by have := h _ (.step e k); omega

omit [DecidableEq V] in
theorem Far.near (h : Far G j x (m+1)) (e : y = x ∨ G x y) : Far G j y m := by
  rcases e with e | e
  · subst e; exact fun n k => by have := h n k; omega
  · exact h.next e

omit [DecidableEq V] in
theorem Far.ne (h : Far G j x (m+1)) : x ≠ j := by
  intro e; subst e; have := h 0 (.stay _); omega

omit [DecidableEq V] in
theorem out_one {d : Nat} (sym : ∀ x y, G x y → G y x) (lev : Level G j s d)
    (hx : s (c,x) = true) (fx : Far G j x m) : m ≤ d := by
  obtain ⟨e,h1,h2⟩ := lev
  by_cases q : c = e
  · subst q
    obtain ⟨n,le,p⟩ := h1 x hx
    have := fx _ (p.back sym)
    omega
  · have : c = !e := by cases c <;> cases e <;> simp_all
    subst this
    obtain ⟨n,le,p⟩ := h2 x hx
    have := fx _ (p.back sym)
    omega

omit [DecidableEq V] in
theorem out_two {d : Nat} (sym : ∀ x y, G x y → G y x) (lev : Level G j s d)
    (hx : ∀ c, s (c,x) = true) (fx : Far G j x (m+1)) : m + 2 ≤ d := by
  obtain ⟨e,_,h2⟩ := lev
  obtain ⟨n,le,p⟩ := h2 x (hx _)
  have := fx _ (p.back sym)
  omega

/-- Each row shows a vertex and nothing else. -/
theorem ends_on {y x z : V} (h : ends b y x (c,z) = true) :
    (c = b ∧ z = y) ∨ (c = (!b) ∧ z = x) := by
  by_cases e : c = b
  · simp [ends,e] at h; exact Or.inl ⟨e,h⟩
  · simp [ends,e] at h
    exact Or.inr ⟨by cases b <;> cases c <;> simp_all,h⟩

theorem ends_same {y x z : V} : ends b y x (b,z) = true ↔ z = y := by simp [ends]

theorem ends_other {y x z : V} : ends b y x (!b,z) = true ↔ z = x := by
  cases b <;> simp [ends]

omit [DecidableEq V] in
/-- The only bar of a row cannot leave. -/
theorem keep_last {l : Bool × V} (ok : ∃ x, t (b,x) = true) (f : Flip l s t)
    (on : s (b,x) = true) (one : ∀ z, s (b,z) = true → z = x) : t (b,x) = true := by
  by_cases e : (b,x) = l
  · subst e
    obtain ⟨z,hz⟩ := ok
    have ne : z ≠ x := by
      intro e; rw [e,flip_off f on] at hz; cases hz
    rw [f.2 _ (fun e => ne (congrArg Prod.snd e))] at hz
    exact absurd (one z hz) ne
  · rw [f.2 _ e]; exact on

omit [DecidableEq V] in
theorem flip_new {l l' : Bool × V} (f : Flip l s t) (h : t l' = true) : s l' = true ∨ l' = l := by
  by_cases e : l' = l
  · exact Or.inr e
  · rw [f.2 _ e] at h; exact Or.inl h

omit [DecidableEq V] in
theorem flip_out {l l' : Bool × V} (f : Flip l s t) (on : s l' = true) (off : t l' = false) :
    l' = l := by
  refine Classical.byContradiction fun e => ?_
  rw [f.2 _ e,on] at off; cases off

theorem not_true {a : Bool} (h : ¬ a = true) : a = false := by cases a <;> simp_all

omit [DecidableEq V] in
theorem no_flag {b : Bool} {x y : V} : ((!b,x) = (b,y)) → False := by
  intro e; cases b <;> cases congrArg Prod.fst e

/-- Two changes carry a row from `x` to `z` next to the other row. -/
theorem leap_word (sym : ∀ x y, G x y → G y x) (b : Bool) (ne : x ≠ z) (hx : G x y)
    (hz : y = z ∨ G y z) : Walk (bits (Board G)) (ends b y x) [(!b,z),(!b,x)] (ends (!b) z y) := by
  let both : Bool × V → Bool :=
    fun l => if l.1 = b then decide (l.2 = y) else decide (l.2 = x ∨ l.2 = z)
  have near : ∀ s : Bool × V → Bool, (∃ v, s (!b,v) = true) →
      (∀ v, s (!b,v) = true → v = x ∨ v = z) → (∀ v, s (b,v) = true ↔ v = y) → Board G s := by
    intro s some own other
    have key : ∀ v w, s (!b,v) = true → s (b,w) = true → v = w ∨ G v w := by
      intro v w hv hw
      rw [(other w).mp hw]
      rcases own v hv with e | e
      · rw [e]; exact Or.inr hx
      · rw [e]; exact hz.elim (fun e => Or.inl e.symm) fun e => Or.inr (sym _ _ e)
    constructor
    · intro c
      by_cases e : c = b
      · rw [e]; exact ⟨y,(other y).mpr rfl⟩
      · have : c = !b := by cases b <;> cases c <;> simp_all
        rw [this]; exact some
    · intro v w hv hw
      cases b with
      | true => exact key v w hv hw
      | false => exact (key w v hw hv).elim (fun e => Or.inl e.symm) fun e => Or.inr (sym _ _ e)
  have at1 : ∀ v, both (b,v) = true ↔ v = y := by intro v; simp [both]
  have at2 : ∀ v, both (!b,v) = true ↔ v = x ∨ v = z := by intro v; simp [both]
  have b1 : Board G (ends b y x) := near _ ⟨x,ends_other.mpr rfl⟩
    (fun v h => Or.inl (ends_other.mp h)) fun v => ends_same
  have b2 : Board G both := near _ ⟨x,(at2 x).mpr (Or.inl rfl)⟩ (fun v => (at2 v).mp) at1
  have b3 : Board G (ends (!b) z y) := near _ ⟨z,ends_same.mpr rfl⟩
    (fun v h => Or.inr (ends_same.mp h)) fun v => by
      have := ends_other (b := !b) (y := z) (x := y) (z := v)
      rwa [Bool.not_not] at this
  have f1 : Flip (!b,z) (ends b y x) both := by
    refine ⟨by simp [ends,both,Ne.symm ne],?_⟩
    intro l hl
    obtain ⟨c,v⟩ := l
    show (if c = b then _ else decide (v = x ∨ v = z)) = if c = b then _ else decide (v = x)
    split
    · rfl
    · next h =>
      have : v ≠ z := fun k => hl (by rw [k]; cases b <;> cases c <;> simp_all)
      simp [this]
  have f2 : Flip (!b,x) both (ends (!b) z y) := by
    refine ⟨by simp [ends,both,ne],?_⟩
    intro l hl
    obtain ⟨c,v⟩ := l
    show (if c = !b then decide (v = z) else decide (v = y)) =
      if c = b then decide (v = y) else decide (v = x ∨ v = z)
    by_cases h : c = b
    · subst h; simp
    · have h' : c = !b := by cases b <;> cases c <;> simp_all
      have : v ≠ x := fun k => hl (by rw [k,h'])
      rw [if_pos h',if_neg h]; simp [this]
  exact .move ⟨b1,b2,f1⟩ (.move ⟨b2,b3,f2⟩ (.stay _))

/-- The play in which the two rows leap past each other along a walk. Row `b` shows `y` and the
other row `x`, and the other row moves first. -/
def lace : Bool → V → V → List V → List (Bool × V)
  | b, x, y, [] => [(!b,y),(!b,x)]
  | b, x, y, z :: p => (!b,z) :: (!b,x) :: lace (!b) y z p

omit [DecidableEq V] in
theorem lace_length {p : List V} : ∀ {b : Bool} {x y : V}, (lace b x y p).length = 2*p.length + 2 := by
  induction p with
  | nil => intro b x y; rfl
  | cons z p ih => intro b x y; simp only [lace,List.length_cons,ih]; omega

omit [DecidableEq V] in
theorem lace_one {p : List V} : ∀ {p' : List V} {b : Bool} {x y : V}, p.length = p'.length →
    lace b x y p = lace b x y p' → p = p' := by
  induction p with
  | nil => intro p' b x y h _; exact (List.length_eq_zero.mp h.symm).symm
  | cons z p ih =>
    intro p' b x y h e
    cases p' with
    | nil => cases h
    | cons z' p' =>
      simp only [lace,List.cons.injEq,Prod.mk.injEq,true_and] at e
      obtain ⟨e1,e2⟩ := e
      subst e1
      rw [ih (Nat.succ.inj h) e2]

theorem race_walk (sym : ∀ x y, G x y → G y x) {p : List V} (h : Trail G y p j) :
    ∀ {b x}, G x y → Far G j x (p.length+1) →
      Walk (bits (Board G)) (ends b y x) (lace b x y p) (diag j) := by
  induction h with
  | stay y =>
    intro b x e far
    have := leap_word sym b (z := y) (y := y) far.ne e (Or.inl rfl)
    rwa [ends_diag] at this
  | @step y z j p e k ih =>
    intro b x e' far
    have ne : x ≠ z := by
      intro h; subst h; have := far _ k.hop; rw [List.length_cons] at this; omega
    exact (leap_word sym b ne e' (Or.inr e)).join (ih e (far.next e'))

omit [DecidableEq V] in
theorem near_to (sym : ∀ x y, G x y → G y x) (h : Board G s) {b : Bool}
    (hx : s (b,x) = true) (hy : s (!b,y) = true) : y = x ∨ G x y :=
  (board_near sym h hx hy).imp id (sym _ _)

/-- **One leap is forced.** Row `b` shows `y` and the other row `x`, one step farther from `j`. If
the play has no spare change then the other row moves to a vertex that is next to `y` and one step
closer to `j`, or to `j` itself at the end. -/
theorem race_step (sym : ∀ x y, G x y → G y x) (e : G x y) (fx : Far G j x (n+1))
    (ly : Least (Hop G y j) n) {w : List (Bool × V)}
    (h : Walk (bits (Board G)) (ends b y x) w (diag j)) (len : w.length = 2*n+2) :
    ∃ z w', w = (!b,z) :: (!b,x) :: w' ∧ Walk (bits (Board G)) (ends (!b) z y) w' (diag j) ∧
      ((n = 0 ∧ z = j) ∨ (0 < n ∧ G y z ∧ Least (Hop G z j) (n-1))) := by
  have fy : Far G j y n := ly.2
  obtain _ | ⟨⟨c,z⟩,w⟩ := w
  · simp at len
  obtain ⟨t,⟨_,at',f⟩,h1⟩ := walk_cons h
  rw [List.length_cons] at len
  have sx : ends b y x (!b,x) = true := ends_other.mpr rfl
  have sy : ends b y x (b,y) = true := ends_same.mpr rfl
  have tx : t (!b,x) = true := keep_last (at'.1 _) f sx fun z h => ends_other.mp h
  have ty : t (b,y) = true := keep_last (at'.1 _) f sy fun z h => ends_same.mp h
  have tz : t (c,z) = true := flip_on f (not_true fun h => by
    have := flip_off f h
    rcases ends_on h with ⟨e1,e2⟩ | ⟨e1,e2⟩
    · rw [e1,e2,ty] at this; cases this
    · rw [e1,e2,tx] at this; cases this)
  obtain ⟨a,d,ad,lev,near⟩ := board_count sym h1
  have hd := out_one sym lev tx fx
  have old : ∀ c' z', t (c',z') = true → (c' = b ∧ z' = y) ∨ (c' = (!b) ∧ z' = x) ∨
      (c',z') = (c,z) := by
    intro c' z' h
    rcases flip_new f h with h | h
    · rcases ends_on h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have found : c = (!b) ∧ ∃ m, Hop G z j m ∧ (m = 0 ∨ m + 1 ≤ n) := by
    rcases near with both | ⟨c',z',m,hz,hop,le⟩
    · rcases old _ _ (both (!b)) with ⟨h,_⟩ | ⟨_,h⟩ | h
      · cases b <;> cases h
      · exact absurd h.symm fx.ne
      · cases h; exact ⟨rfl,0,.stay _,Or.inl rfl⟩
    · rcases old _ _ hz with ⟨_,h⟩ | ⟨_,h⟩ | h
      · subst h; have := fy _ hop; omega
      · subst h; have := fx _ hop; omega
      · cases h
        by_cases q : c = b
        · subst q
          have := fx.near (near_to sym at' tx (by rw [Bool.not_not]; exact hz)) m hop
          omega
        · exact ⟨by cases b <;> cases c <;> simp_all,m,hop,Or.inr (by omega)⟩
  obtain ⟨e1,m,hop,hm⟩ := found
  subst e1
  have nz : z = y ∨ G y z := (near_to sym at' ty tz)
  have last : (n = 0 ∧ z = j) ∨ (0 < n ∧ G y z ∧ Least (Hop G z j) (n-1)) := by
    rcases Nat.eq_zero_or_pos n with h0 | pos
    · have : m = 0 := by omega
      subst this
      cases hop; exact Or.inl ⟨h0,rfl⟩
    · have g : G y z := by
        rcases nz with h | h
        · subst h; have := fy _ hop; omega
        · exact h
      have := fy _ (.step g hop)
      have hm : m = n - 1 := by omega
      subst hm
      exact Or.inr ⟨pos,g,hop,fun k hk => by have := fy _ (.step g hk); omega⟩
  obtain _ | ⟨⟨c',z'⟩,w⟩ := w
  · simp at len
  obtain ⟨r,⟨_,ar,g⟩,h2⟩ := walk_cons h1
  rw [List.length_cons] at len
  have onb : ∀ z', t (b,z') = true → z' = y := by
    intro z' h
    rcases old _ _ h with ⟨_,h⟩ | ⟨h,_⟩ | h
    · exact h
    · cases b <;> cases h
    · exact (no_flag h.symm).elim
  have ry : r (b,y) = true := keep_last (ar.1 _) g ty onb
  have rx : r (!b,x) = false := not_true fun rx => by
    obtain ⟨a,d,ad,lev,near⟩ := board_count sym h2
    have hd := out_one sym lev rx fx
    obtain _ | k := n
    · omega
    have inb : ∀ q, r (b,q) = true → Far G j q (k+1) := by
      intro q hq
      exact fx.near (near_to sym ar rx (by rw [Bool.not_not]; exact hq))
    rcases near with both | ⟨c1,q,m,hq,hop,le⟩
    · exact (inb j (both b)).ne rfl
    · by_cases h : c1 = b
      · subst h; have := inb q hq m hop; omega
      · have : c1 = !b := by cases b <;> cases c1 <;> simp_all
        subst this
        have := fy.near (near_to sym ar ry hq) m hop
        omega
  have hx := flip_out g tx rx
  cases hx
  refine ⟨z,w,rfl,?_,last⟩
  have zx : z ≠ x := by
    intro h; subst h
    rcases last with ⟨_,h⟩ | ⟨_,_,h⟩
    · exact fx.ne h
    · have := fx _ h.1; omega
  have : r = ends (!b) z y := by
    funext l
    obtain ⟨c1,q⟩ := l
    have key : r (c1,q) = true ↔ ends (!b) z y (c1,q) = true := by
      constructor
      · intro hr
        by_cases hc : c1 = b
        · subst hc
          rw [g.2 _ (fun e => no_flag e.symm)] at hr
          have := ends_other (b := !c1) (y := z) (x := y) (z := q)
          rw [Bool.not_not] at this
          exact this.mpr (onb q hr)
        · have hc : c1 = !b := by cases b <;> cases c1 <;> simp_all
          subst hc
          have ne : q ≠ x := by intro e; rw [e,rx] at hr; cases hr
          rw [g.2 _ (fun e => ne (congrArg Prod.snd e))] at hr
          rcases old _ _ hr with ⟨h,_⟩ | ⟨_,h⟩ | h
          · cases b <;> cases h
          · exact absurd h ne
          · exact ends_same.mpr (congrArg Prod.snd h)
      · intro h
        rcases ends_on h with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · subst h1; subst h2
          rw [g.2 _ (fun e => zx (congrArg Prod.snd e))]; exact tz
        · rw [Bool.not_not] at h1
          subst h1; subst h2; exact ry
    exact Bool.eq_iff_iff.mpr key
  rw [← this]; exact h2

/-- After the first leap the whole play is forced. -/
theorem race_forced (sym : ∀ x y, G x y → G y x) : ∀ {n b x y} {w : List (Bool × V)}, G x y →
    Far G j x (n+1) → Least (Hop G y j) n → Walk (bits (Board G)) (ends b y x) w (diag j) →
    w.length = 2*n+2 → ∃ p, Trail G y p j ∧ p.length = n ∧ w = lace b x y p := by
  intro n
  induction n with
  | zero =>
    intro b x y w e fx ly h len
    obtain ⟨z,w',hw,_,h1 | ⟨h1,_⟩⟩ := race_step sym e fx ly h len
    · have := least_zero.mp ly
      subst this
      rw [hw] at len
      have : w' = [] := by simpa using len
      subst this
      exact ⟨[],.stay _,rfl,by rw [hw,h1.2]; rfl⟩
    · omega
  | succ n ih =>
    intro b x y w e fx ly h len
    obtain ⟨z,w',hw,h2,⟨h1,_⟩ | ⟨_,g,lz⟩⟩ := race_step sym e fx ly h len
    · omega
    · rw [hw] at len
      obtain ⟨p,hp,lp,e'⟩ := ih g ly.2 lz h2 (by simp at len; omega)
      exact ⟨z :: p,.step g hp,by rw [List.length_cons,lp],by rw [hw,e']; rfl⟩

/-- The first two changes of a play without spare changes, for two vertices that are not
neighbors. -/
theorem board_first (sym : ∀ x y, G x y → G y x) (li : Least (Hop G i j) (n+2))
    {w : List (Bool × V)} (h : Walk (bits (Board G)) (diag i) w (diag j))
    (len : w.length = 2*(n+2)+2) :
    ∃ c z w', w = (c,z) :: (c,i) :: w' ∧ G i z ∧ Least (Hop G z j) (n+1) ∧
      Walk (bits (Board G)) (ends c z i) w' (diag j) := by
  have fi : Far G j i (n+2) := li.2
  obtain _ | ⟨⟨c,z⟩,w⟩ := w
  · simp at len
  obtain ⟨t,⟨_,at',f⟩,h1⟩ := walk_cons h
  rw [List.length_cons] at len
  have ti : ∀ b, t (b,i) = true := fun b =>
    keep_last (at'.1 b) f (diag_on.mpr rfl) fun z h => diag_on.mp h
  have tz : t (c,z) = true := flip_on f (not_true fun h => by
    have := flip_off f h
    rw [diag_on.mp h,ti] at this; cases this)
  have old : ∀ c' z', t (c',z') = true → z' = i ∨ (c',z') = (c,z) := by
    intro c' z' h
    exact (flip_new f h).elim (fun h => Or.inl (diag_on.mp h)) Or.inr
  obtain ⟨a,d,ad,lev,near⟩ := board_count sym h1
  have hd := out_two sym lev ti fi
  have nz : z = i ∨ G i z := near_to sym at' (ti (!c)) (by rw [Bool.not_not]; exact tz)
  have found : ∃ m, Hop G z j m ∧ m + 1 ≤ n + 2 := by
    rcases near with both | ⟨c',z',m,hz,hop,le⟩
    · exfalso
      rcases old _ _ (both false) with h | h
      · exact fi.ne h.symm
      · rcases old _ _ (both true) with h' | h'
        · exact fi.ne h'.symm
        · have := h.trans h'.symm; cases this
    · rcases old _ _ hz with h | h
      · subst h; have := fi _ hop; omega
      · cases h; exact ⟨m,hop,by omega⟩
  obtain ⟨m,hop,hm⟩ := found
  have zi : z ≠ i := by intro h; subst h; have := fi _ hop; omega
  have g : G i z := nz.resolve_left zi
  have := fi _ (.step g hop)
  have hm : m = n + 1 := by omega
  subst hm
  have lz := least_step li g hop
  obtain _ | ⟨⟨c',z'⟩,w⟩ := w
  · simp at len
  obtain ⟨r,⟨_,ar,g'⟩,h2⟩ := walk_cons h1
  rw [List.length_cons] at len
  have oni : ∀ z', t (!c,z') = true → z' = i := by
    intro z' h
    rcases old _ _ h with h | h
    · exact h
    · exact (no_flag h).elim
  have ri : r (!c,i) = true := keep_last (ar.1 _) g' (ti _) oni
  have rc : r (c,i) = false := not_true fun rc => by
    have both : ∀ b, r (b,i) = true := by
      intro b
      by_cases h : b = c
      · rw [h]; exact rc
      · have : b = !c := by cases b <;> cases c <;> simp_all
        rw [this]; exact ri
    obtain ⟨a,d,ad,lev,near⟩ := board_count sym h2
    have hd := out_two sym lev both fi
    have all : ∀ c1 q, r (c1,q) = true → Far G j q (n+1) := fun c1 q hq =>
      fi.near (near_to sym ar (both (!c1)) (by rw [Bool.not_not]; exact hq))
    rcases near with h | ⟨c1,q,m,hq,hop,le⟩
    · exact (all _ _ (h c)).ne rfl
    · have := all _ _ hq _ hop; omega
  cases flip_out g' (ti c) rc
  refine ⟨c,z,w,rfl,g,lz,?_⟩
  have : r = ends c z i := by
    funext l
    obtain ⟨c1,q⟩ := l
    have key : r (c1,q) = true ↔ ends c z i (c1,q) = true := by
      constructor
      · intro hr
        by_cases hc : c1 = c
        · subst hc
          have ne : q ≠ i := by intro e; rw [e,rc] at hr; cases hr
          rw [g'.2 _ (fun e => ne (congrArg Prod.snd e))] at hr
          rcases old _ _ hr with h | h
          · exact absurd h ne
          · exact ends_same.mpr (congrArg Prod.snd h)
        · have hc : c1 = !c := by cases c <;> cases c1 <;> simp_all
          subst hc
          rw [g'.2 _ (fun e => no_flag e)] at hr
          exact ends_other.mpr (oni q hr)
      · intro h
        rcases ends_on h with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · subst h1; subst h2
          rw [g'.2 _ (fun e => zi (congrArg Prod.snd e))]; exact tz
        · subst h1; subst h2; exact ri
    exact Bool.eq_iff_iff.mpr key
  rw [← this]; exact h2

/-- The two plays along a walk. Either row can move first. -/
def laces (i : V) (p : List V) : List (List (Bool × V)) := [lace false i i p,lace true i i p]

/-- The shortest plays between two different vertices that are not neighbors are exactly the two
plays along each shortest walk. -/
theorem board_plays (sym : ∀ x y, G x y → G y x) (li : Least (Hop G i j) n) (far : 2 ≤ n)
    (w : List (Bool × V)) :
    Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length = 2*n+2 ↔
      ∃ p, (Trail G i p j ∧ p.length = n) ∧ w ∈ laces i p := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2,by omega⟩
  constructor
  · intro ⟨h,len⟩
    obtain ⟨c,z,w',hw,e,lz,h'⟩ := board_first sym li h len
    rw [hw] at len
    obtain ⟨p,hp,lp,e'⟩ := race_forced sym e li.2 lz h' (by simp at len; omega)
    refine ⟨z :: p,⟨.step e hp,by rw [List.length_cons,lp]⟩,?_⟩
    have : w = lace (!c) i i (z :: p) := by rw [hw,e']; simp [lace]
    rw [this]
    cases c <;> simp [laces]
  · intro ⟨p,⟨hp,lp⟩,hw⟩
    have key : ∀ b, Walk (bits (Board G)) (diag i) (lace b i i p) (diag j) ∧
        (lace b i i p).length = 2*(n+2)+2 := by
      intro b
      refine ⟨?_,by rw [lace_length,lp]⟩
      cases hp with
      | stay => cases lp
      | @step _ y _ p e hp =>
        have lp : p.length = n + 1 := Nat.succ.inj lp
        have ne : i ≠ y := by
          intro h; subst h; have := li.2 _ hp.hop; omega
        rw [← ends_diag b i]
        have first : Walk (bits (Board G)) (ends b i i) [(!b,y),(!b,i)] (ends (!b) y i) := by
          have f1 : Flip (!b,y) (ends b i i) (over (!b) i y 1 0) := by
            have := over_up (p := 0) (q := 0) ne (!b) (by omega)
            rw [over_low] at this
            rw [ends_diag]; exact this
          have f2 : Flip (!b,i) (over (!b) i y 1 0) (ends (!b) y i) := by
            have := over_up (p := 1) (q := 0) ne (!b) (by omega)
            have e : over (!b) i y 2 0 = ends (!b) y i := by
              funext l
              obtain ⟨c,x⟩ := l
              by_cases h : c = !b <;> simp [over,row,ends,h]
            rw [← e]; exact this
          have legal : ∀ p q, Board G (over (!b) i y p q) := fun p q => (over_full sym e _ p q).1
          have b1 : Board G (ends b i i) := by rw [ends_diag]; exact (diag_full i).1
          have b3 : Board G (ends (!b) y i) := by
            have e : over (!b) i y 2 0 = ends (!b) y i := by
              funext l
              obtain ⟨c,x⟩ := l
              by_cases h : c = !b <;> simp [over,row,ends,h]
            rw [← e]; exact legal _ _
          exact .move ⟨b1,legal _ _,f1⟩ (.move ⟨legal _ _,b3,f2⟩ (.stay _))
        refine first.join (race_walk sym hp e ?_)
        intro m hm
        have := li.2 m hm
        omega
    simp only [laces,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hw
    rcases hw with h | h <;> rw [h]
    · exact key _
    · exact key _

/-- **The number of shortest plays on the crossing board.** For two vertices that are neither
equal nor neighbors it is twice the number of shortest walks. -/
theorem board_number (sym : ∀ x y, G x y → G y x) (li : Least (Hop G i j) n) (far : 2 ≤ n)
    {c : Nat} (walks : Number (fun p => Trail G i p j ∧ p.length = n) c) :
    Number (fun w => Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length = 2*n+2) (c*2) := by
  have start : ∀ {p b}, p.length = n → ∃ z, (lace b i i p).head? = some (!b,z) := by
    intro p b h
    cases p with
    | nil => rw [List.length_nil] at h; omega
    | cons z p => exact ⟨z,rfl⟩
  have flag : ∀ {p p' b b'}, p.length = n → p'.length = n → lace b i i p = lace b' i i p' →
      b = b' := by
    intro p p' b b' h h' e
    obtain ⟨z,a⟩ := start (b := b) h
    obtain ⟨z',a'⟩ := start (b := b') h'
    rw [e,a'] at a
    have := congrArg Prod.fst (Option.some.inj a)
    cases b <;> cases b' <;> first | rfl | cases this
  refine (walks.bind (f := laces i) (k := 2) ?_ ?_).congr fun w => (board_plays sym li far w).symm
  · intro p ⟨_,lp⟩
    refine ⟨?_,rfl⟩
    have : lace false i i p ≠ lace true i i p := fun e => by cases flag lp lp e
    simp [laces,this]
  · intro p p' w ⟨_,lp⟩ ⟨_,lp'⟩ h h'
    have get : ∀ {p}, w ∈ laces i p → ∃ b, w = lace b i i p := by
      intro p h
      simp only [laces,List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
    obtain ⟨b,h⟩ := get h
    obtain ⟨b',h'⟩ := get h'
    have e := h.symm.trans h'
    cases flag lp lp' e
    exact lace_one (lp.trans lp'.symm) e

/-! ### Neighbors -/

omit [DecidableEq V] in
theorem flip_mem {A : (Bool × V → Bool) → Prop} {w : List (Bool × V)} {l : Bool × V}
    (h : Walk (bits A) s w t) (ne : s l ≠ t l) : l ∈ w := by
  induction h with
  | stay => exact absurd rfl ne
  | @move s r t l' w c _ ih =>
    by_cases e : l = l'
    · rw [e]; exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (ih (by rw [c.2.2.2 _ e]; exact ne))

/-- The shortest plays between neighbors on the crossing board are the six orders of one edge. -/
theorem board_plays_one (sym : ∀ x y, G x y → G y x) (e : G i j) (ne : i ≠ j)
    (w : List (Bool × V)) :
    Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length = 4 ↔ w ∈ orders i j := by
  constructor
  · intro ⟨h,len⟩
    let F : V → V → Prop := fun x y => (x = i ∧ y = j) ∨ (x = j ∧ y = i)
    have fs : ∀ x y, F x y → F y x := by
      intro x y h; exact h.elim (fun h => Or.inr ⟨h.2,h.1⟩) fun h => Or.inl ⟨h.2,h.1⟩
    have free : NoTriangle F := by
      intro x y z a b c
      rcases a with ⟨a,a'⟩ | ⟨a,a'⟩ <;> rcases b with ⟨b,b'⟩ | ⟨b,b'⟩ <;>
        rcases c with ⟨c,c'⟩ | ⟨c,c'⟩ <;> subst_vars <;> exact ne (by first | assumption | (symm; assumption) | rfl)
    have inside : ∀ l, l ∈ w → l ∈ [(false,i),(false,j),(true,i),(true,j)] := by
      refine full_list ?_ ?_ (by rw [len]; exact Nat.le_refl _)
      · simp [ne]
      · intro l hl
        refine flip_mem h ?_
        have nj := Ne.symm ne
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with h | h | h | h <;> subst h <;> simp [diag,ne,nj]
    have only : ∀ {s : Bool × V → Bool} {w t}, Walk (bits (Board G)) s w t →
        (∀ l, l ∈ w → l.2 = i ∨ l.2 = j) → (∀ b x, s (b,x) = true → x = i ∨ x = j) →
        Walk (bits (FullBoard F)) s w t := by
      have legal : ∀ {s}, Board G s → (∀ b x, s (b,x) = true → x = i ∨ x = j) → FullBoard F s := by
        intro s hs os
        refine full_of hs.1 fun b c x y hx hy => ?_
        rcases os _ _ hx with h | h <;> rcases os _ _ hy with h' | h'
        · exact Or.inl (h.trans h'.symm)
        · exact Or.inr (Or.inl ⟨h,h'⟩)
        · exact Or.inr (Or.inr ⟨h,h'⟩)
        · exact Or.inl (h.trans h'.symm)
      intro s w t h
      induction h with
      | stay => intro _ _; exact .stay _
      | @move s r t l w c _ ih =>
        intro hl os
        have or' : ∀ b x, r (b,x) = true → x = i ∨ x = j := by
          intro b x hx
          rcases flip_new c.2.2 hx with h | h
          · exact os b x h
          · have := hl l (List.mem_cons_self _ _)
            rwa [← h] at this
        exact .move ⟨legal c.1 os,legal c.2.1 or',c.2.2⟩
          (ih (fun l h => hl l (List.mem_cons_of_mem _ h)) or')
    have h' := only h (fun l hl => by
      have := inside l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with h | h | h | h <;> subst h <;> simp)
      fun b x hx => Or.inl (diag_on.mp hx)
    have li : Least (Hop F i j) 1 := by
      refine ⟨.step (Or.inl ⟨rfl,rfl⟩) (.stay _),?_⟩
      intro k hk
      cases hk with
      | stay => exact absurd rfl ne
      | step => omega
    obtain ⟨p,⟨hp,lp⟩,hw⟩ := (full_plays fs free li w).mp ⟨h',len⟩
    cases hp with
    | stay => cases lp
    | step _ hp =>
      cases hp with
      | step => simp at lp
      | stay =>
        obtain ⟨o,ho,r,hr,e⟩ := mem_weaves.mp hw
        simp only [weaves,List.mem_singleton] at hr
        rw [hr,List.append_nil] at e
        rw [← e]; exact ho
  · intro hw
    refine ⟨?_,orders_length hw⟩
    have h := orders_walk sym e ne hw
    have mono : ∀ {s w t}, Walk (bits (FullBoard G)) s w t → Walk (bits (Board G)) s w t := by
      intro s w t h
      induction h with
      | stay => exact .stay _
      | move c _ ih => exact .move ⟨c.1.1,c.2.1.1,c.2.2⟩ ih
    exact mono h

/-- Between neighbors the crossing board has exactly six shortest plays. -/
theorem board_number_one (sym : ∀ x y, G x y → G y x) (e : G i j) (ne : i ≠ j) :
    Number (fun w => Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length = 4) 6 :=
  ⟨orders i j,orders_nodup ne,rfl,fun w => (board_plays_one sym e ne w).symm⟩

end

section
variable {V : Type u} {E : Type v} {tip : E → Bool → V} {x y z : V} {e f : E} {b c : Bool}

/-! ## The board as a machine for its graph -/

/-- Two vertices are joined if some edge has them as its two ends. -/
def Joined (tip : E → Bool → V) (x y : V) : Prop := ∃ e b, tip e b = x ∧ tip e (!b) = y

/-- A graph without loops and without parallel edges. -/
structure Plain (tip : E → Bool → V) : Prop where
  proper : ∀ e, tip e false ≠ tip e true
  single : ∀ e f b, tip e false = tip f b → tip e true = tip f (!b) → e = f

theorem joined_sym (x y : V) : Joined tip x y → Joined tip y x :=
  fun ⟨e,b,h,k⟩ => ⟨e,!b,k,by rw [Bool.not_not]; exact h⟩

theorem joined_edge (e : E) (b : Bool) : Joined tip (tip e b) (tip e (!b)) := ⟨e,b,rfl,rfl⟩

variable [DecidableEq V]

/-- A legal setting of the board with posts between the rows and inside them. -/
abbrev Setting (tip : E → Bool → V) := {s : Bool × V → Bool // FullBoard (Joined tip) s}

/-- One bar is switched on or off. -/
def One {V : Type u} {A : (Bool × V → Bool) → Prop} (s t : {s // A s}) : Prop :=
  ∃ l, Flip l s.1 t.1

theorem One.back {V : Type u} {A : (Bool × V → Bool) → Prop} {s t : {s // A s}} (h : One s t) :
    One t s := let ⟨l,f⟩ := h; ⟨l,Flip.back f⟩

/-- Every bar that is on belongs to an end of the edge `e`. -/
def Along (tip : E → Bool → V) (e : E) (s : Bool × V → Bool) : Prop :=
  ∀ b x, s (b,x) = true → x = tip e false ∨ x = tip e true

open Classical in
/-- Where the player is. A setting in which both rows show only `v` is at the station `v`. Any
other setting with bars of the two ends of an edge alone is in the corridor of this edge. The last
line is a value for other settings. There are none if the graph has no triangle. -/
noncomputable def place (s : Setting tip) : V ⊕ E :=
  if h : ∃ v, s.1 = diag v then .inl (Classical.choose h)
  else if h : ∃ e, Along tip e s.1 then .inr (Classical.choose h)
  else .inl (Classical.choose (s.2.1.1 false))

theorem diag_inj {v w : V} (h : diag v = diag w) : v = w :=
  diag_on.mp (h ▸ diag_on.mpr rfl : diag w (false,v) = true)

theorem row_fit {u v : V} (ne : u ≠ v) {r : V → Bool} (some : ∃ x, r x = true)
    (only : ∀ x, r x = true → x = u ∨ x = v) : ∃ p, p ≤ 2 ∧ r = row u v p := by
  have fit : ∀ p, (r u = true ↔ p ≤ 1) → (r v = true ↔ 1 ≤ p) → r = row u v p := by
    intro p hu hv
    funext x
    refine Bool.eq_iff_iff.mpr ?_
    rw [row_on]
    constructor
    · intro h
      rcases only x h with e | e <;> subst e
      · exact Or.inl ⟨rfl,hu.mp h⟩
      · exact Or.inr ⟨rfl,hv.mp h⟩
    · rintro (⟨e,h⟩ | ⟨e,h⟩) <;> subst e
      · exact hu.mpr h
      · exact hv.mpr h
  cases hu : r u <;> cases hv : r v
  · obtain ⟨x,hx⟩ := some
    rcases only x hx with e | e <;> subst e
    · rw [hu] at hx; cases hx
    · rw [hv] at hx; cases hx
  · exact ⟨2,by omega,fit 2 (by simp [hu]) (by simp [hv])⟩
  · exact ⟨0,by omega,fit 0 (by simp [hu]) (by simp [hv])⟩
  · exact ⟨1,by omega,fit 1 (by simp [hu]) (by simp [hv])⟩

/-- A setting along an edge that is no home stands strictly between the two homes of the edge. -/
theorem along_over (pl : Plain tip) {s : Bool × V → Bool} (some : ∀ b, ∃ x, s (b,x) = true)
    (no : ¬ ∃ v, s = diag v) (h : Along tip e s) :
    ∃ p q, p ≤ 2 ∧ q ≤ 2 ∧ 1 ≤ p + q ∧ p + q ≤ 3 ∧
      s = over false (tip e false) (tip e true) p q := by
  obtain ⟨p,hp,ep⟩ := row_fit (pl.proper e) (some false) (h false)
  obtain ⟨q,hq,eq⟩ := row_fit (pl.proper e) (some true) (h true)
  have es : s = over false (tip e false) (tip e true) p q := by
    funext l
    obtain ⟨b,x⟩ := l
    cases b
    · exact congrFun ep x
    · exact congrFun eq x
  refine ⟨p,q,hp,hq,?_,?_,es⟩
  · refine Classical.byContradiction fun n => no ?_
    have h1 : p = 0 := by omega
    have h2 : q = 0 := by omega
    subst h1; subst h2
    exact ⟨_,es.trans (over_low _ _ _)⟩
  · refine Classical.byContradiction fun n => no ?_
    have h1 : p = 2 := by omega
    have h2 : q = 2 := by omega
    subst h1; subst h2
    exact ⟨_,es.trans (over_high _ _ _)⟩

/-- Away from the homes both ends of the edge show. -/
theorem over_both {u v : V} {p q : Nat} (low : 1 ≤ p + q) (high : p + q ≤ 3) (hp : p ≤ 2)
    (hq : q ≤ 2) : (∃ c, over b u v p q (c,u) = true) ∧ ∃ c, over b u v p q (c,v) = true := by
  constructor
  · by_cases h : p ≤ 1
    · exact ⟨b,over_same.trans (row_on.mpr (Or.inl ⟨rfl,h⟩))⟩
    · exact ⟨!b,over_other.trans (row_on.mpr (Or.inl ⟨rfl,by omega⟩))⟩
  · by_cases h : 1 ≤ p
    · exact ⟨b,over_same.trans (row_on.mpr (Or.inr ⟨rfl,h⟩))⟩
    · exact ⟨!b,over_other.trans (row_on.mpr (Or.inr ⟨rfl,by omega⟩))⟩

theorem over_away {u v w : V} {p q : Nat} (ne : u ≠ v) (low : 1 ≤ p + q) (high : p + q ≤ 3)
    (hp : p ≤ 2) (hq : q ≤ 2) : over b u v p q ≠ diag w := by
  intro h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := over_both (b := b) (u := u) (v := v) low high hp hq
  rw [h,diag_on] at hc hd
  exact ne (hc.trans hd.symm)

theorem along_one (pl : Plain tip) {s : Bool × V → Bool} (some : ∀ b, ∃ x, s (b,x) = true)
    (no : ¬ ∃ v, s = diag v) (h : Along tip e s) (k : Along tip f s) : e = f := by
  obtain ⟨p,q,hp,hq,low,high,es⟩ := along_over pl some no h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := over_both (b := false) (u := tip e false) (v := tip e true) low high hp hq
  rw [← es] at hc hd
  have ne := pl.proper e
  rcases k _ _ hc with a | a <;> rcases k _ _ hd with a' | a'
  · exact absurd (a.trans a'.symm) ne
  · exact pl.single e f false a a'
  · exact pl.single e f true a a'
  · exact absurd (a.trans a'.symm) ne

/-- Without triangles every setting is a home or lies along an edge. -/
theorem along_some (free : NoTriangle (Joined tip)) {s : Bool × V → Bool}
    (h : FullBoard (Joined tip) s) (no : ¬ ∃ v, s = diag v) : ∃ e, Along tip e s := by
  have near := fun {b c x y} => @full_near V (Joined tip) x y s joined_sym h b c
  obtain ⟨x,hx⟩ := h.1.1 false
  have : ∃ c y, s (c,y) = true ∧ y ≠ x := by
    refine Classical.byContradiction fun n => no ⟨x,?_⟩
    have all : ∀ c y, s (c,y) = true → y = x := fun c y hy =>
      Classical.byContradiction fun k => n ⟨c,y,hy,k⟩
    funext l
    obtain ⟨c,y⟩ := l
    refine Bool.eq_iff_iff.mpr ⟨fun hy => diag_on.mpr (all c y hy),fun hy => ?_⟩
    rw [diag_on] at hy
    subst hy
    obtain ⟨z,hz⟩ := h.1.1 c
    rw [← all c z hz]; exact hz
  obtain ⟨c,y,hy,ne⟩ := this
  have g := (near hx hy).resolve_left (Ne.symm ne)
  have two : ∀ d z, s (d,z) = true → z = x ∨ z = y := by
    intro d z hz
    rcases near hx hz with a | a
    · exact Or.inl a.symm
    · rcases near hy hz with a' | a'
      · exact Or.inr a'.symm
      · exact (free _ _ _ g a' a).elim
  obtain ⟨e,b,ex,ey⟩ := g
  refine ⟨e,fun d z hz => ?_⟩
  rcases two d z hz with a | a <;> cases b
  · exact Or.inl (a.trans ex.symm)
  · exact Or.inr (a.trans ex.symm)
  · exact Or.inr (a.trans ey.symm)
  · exact Or.inl (a.trans ey.symm)

/-- **Stations.** The station of `v` is its home alone. -/
theorem place_station (free : NoTriangle (Joined tip)) {s : Setting tip} {v : V} :
    place s = .inl v ↔ s.1 = diag v := by
  unfold place
  constructor
  · intro h
    split at h
    · next k => rw [Classical.choose_spec k,Sum.inl.inj h]
    · next k =>
      split at h
      · cases h
      · next k' => exact absurd (along_some free s.2 k) k'
  · intro h
    have k : ∃ v, s.1 = diag v := ⟨v,h⟩
    rw [dif_pos k]
    exact congrArg Sum.inl (diag_inj ((Classical.choose_spec k).symm.trans h))

/-- **Corridors.** The corridor of an edge holds the settings with bars of its two ends alone,
without the two homes. -/
theorem place_corridor (pl : Plain tip) {s : Setting tip} :
    place s = .inr e ↔ (¬ ∃ v, s.1 = diag v) ∧ Along tip e s.1 := by
  unfold place
  constructor
  · intro h
    split at h
    · cases h
    · next k =>
      split at h
      · next k' => exact ⟨k,Sum.inr.inj h ▸ Classical.choose_spec k'⟩
      · cases h
  · intro ⟨k,h⟩
    have k' : ∃ e, Along tip e s.1 := ⟨e,h⟩
    rw [dif_neg k,dif_pos k']
    exact congrArg Sum.inr (along_one pl s.2.1.1 k (Classical.choose_spec k') h)

/-- The setting over the edge `e` with the rows at `p` and `q`. -/
def cell (tip : E → Bool → V) (e : E) (p q : Nat) : Setting tip :=
  ⟨over false (tip e false) (tip e true) p q,over_full joined_sym (joined_edge e false) _ _ _⟩

theorem cell_place (pl : Plain tip) {p q : Nat} (low : 1 ≤ p + q) (high : p + q ≤ 3)
    (hp : p ≤ 2) (hq : q ≤ 2) : place (cell tip e p q) = .inr e :=
  (place_corridor pl).mpr ⟨fun ⟨_,h⟩ => over_away (pl.proper e) low high hp hq h,
    fun _ _ h => over_on h⟩

theorem place_cell (pl : Plain tip) {s : Setting tip} (h : place s = .inr e) :
    ∃ p q, p ≤ 2 ∧ q ≤ 2 ∧ 1 ≤ p + q ∧ p + q ≤ 3 ∧ s = cell tip e p q := by
  obtain ⟨no,k⟩ := (place_corridor pl).mp h
  obtain ⟨p,q,h1,h2,h3,h4,es⟩ := along_over pl s.2.1.1 no k
  exact ⟨p,q,h1,h2,h3,h4,Subtype.ext es⟩

theorem row_inj {u v : V} (ne : u ≠ v) {p q : Nat} (hp : p ≤ 2) (hq : q ≤ 2)
    (h : row u v p = row u v q) : p = q := by
  have a : p ≤ 1 ↔ q ≤ 1 := by
    have := congrFun h u
    have := Bool.eq_iff_iff.mp this
    simpa [row_on,ne] using this
  have a' : 1 ≤ p ↔ 1 ≤ q := by
    have := congrFun h v
    have := Bool.eq_iff_iff.mp this
    simpa [row_on,Ne.symm ne] using this
  omega

/-- **Seven settings.** Every corridor has exactly seven settings. -/
theorem corridor_seven (pl : Plain tip) (e : E) :
    Number (fun s : Setting tip => place s = .inr e) 7 := by
  refine ⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)].map fun q => cell tip e q.1 q.2,?_,rfl,?_⟩
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_
      (show [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)].Nodup by decide))
    intro a b ha hb ne h
    have small : ∀ a : Nat × Nat, a ∈ [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)] →
        a.1 ≤ 2 ∧ a.2 ≤ 2 := by decide
    have h := congrArg Subtype.val h
    have h1 : row (tip e false) (tip e true) a.1 = row (tip e false) (tip e true) b.1 :=
      funext fun x => congrFun h (false,x)
    have h2 : row (tip e false) (tip e true) a.2 = row (tip e false) (tip e true) b.2 :=
      funext fun x => congrFun h (true,x)
    exact ne (Prod.ext (row_inj (pl.proper e) (small a ha).1 (small b hb).1 h1)
      (row_inj (pl.proper e) (small a ha).2 (small b hb).2 h2))
  · intro s
    rw [List.mem_map]
    constructor
    · intro ⟨a,ha,h⟩
      have small : ∀ a : Nat × Nat, a ∈ [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)] →
          1 ≤ a.1 + a.2 ∧ a.1 + a.2 ≤ 3 ∧ a.1 ≤ 2 ∧ a.2 ≤ 2 := by decide
      obtain ⟨h1,h2,h3,h4⟩ := small a ha
      rw [← h]; exact cell_place pl h1 h2 h3 h4
    · intro h
      obtain ⟨p,q,hp,hq,low,high,es⟩ := place_cell pl h
      refine ⟨(p,q),?_,es.symm⟩
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hp with h | h | h <;> rcases hq with h' | h' | h' <;> subst h <;> subst h' <;>
        first | decide | omega

/-- The board as a machine. All settings are legal. A move inside one corridor is silent. A move
between the corridor of `e` and the home of its end `tip e b` has the label `(e,b)`. -/
def weave (tip : E → Bool → V) : System (Setting tip) (E × Bool) where
  legal _ := True
  quiet s t := One s t ∧ place s = place t
  event s l t := One s t ∧ ((s.1 = diag (tip l.1 l.2) ∧ place t = .inr l.1) ∨
    (place s = .inr l.1 ∧ t.1 = diag (tip l.1 l.2)))

/-- **Nothing else is legal.** Every move stays in one corridor or leads from a corridor to the
home of one of its two ends or back. -/
theorem weave_moves (pl : Plain tip) (free : NoTriangle (Joined tip)) {s t : Setting tip}
    (h : One s t) : (∃ e, place s = .inr e ∧ place t = .inr e) ∨ ∃ l, (weave tip).event s l t := by
  obtain ⟨⟨c,x⟩,f⟩ := h
  by_cases hs : ∃ v, s.1 = diag v
  · obtain ⟨v,hs⟩ := hs
    rw [hs] at f
    obtain ⟨⟨e,b,ev,ex⟩,ne,ht⟩ := home_change t.2 f
    refine Or.inr ⟨(e,b),⟨_,hs ▸ f⟩,Or.inl ⟨by rw [hs,ev],(place_corridor pl).mpr ⟨?_,?_⟩⟩⟩
    · intro ⟨w,h⟩
      exact over_away ne (by omega) (by omega) (by omega) (by omega) (ht.symm.trans h)
    · intro d y hy
      rw [ht] at hy
      rcases over_on hy with a | a <;> cases b
      · exact Or.inl (a.trans ev.symm)
      · exact Or.inr (a.trans ev.symm)
      · exact Or.inr (a.trans ex.symm)
      · exact Or.inl (a.trans ex.symm)
  · obtain ⟨e,he⟩ := along_some free s.2 hs
    have ps : place s = .inr e := (place_corridor pl).mpr ⟨hs,he⟩
    by_cases ht : ∃ v, t.1 = diag v
    · obtain ⟨v,ht⟩ := ht
      have one : ∃ b, tip e b = v := by
        have f := Flip.back f
        rw [ht] at f
        obtain ⟨_,_,k⟩ := home_change s.2 f
        have : s.1 (!c,v) = true := by
          rw [k]; exact over_other.trans (row_on.mpr (Or.inl ⟨rfl,by omega⟩))
        rcases he _ _ this with a | a
        · exact ⟨_,a.symm⟩
        · exact ⟨_,a.symm⟩
      obtain ⟨b,hb⟩ := one
      exact Or.inr ⟨(e,b),⟨_,f⟩,Or.inr ⟨ps,by rw [ht,hb]⟩⟩
    · refine Or.inl ⟨e,ps,(place_corridor pl).mpr ⟨ht,?_⟩⟩
      obtain ⟨p,q,hp,hq,low,high,es⟩ := along_over pl s.2.1.1 hs he
      have f' := f
      rw [es] at f'
      have hx := over_stays joined_sym free (joined_edge e false) ⟨low,high⟩ hp hq t.2 f'
      intro d y hy
      rcases flip_new f hy with h | h
      · exact he _ _ h
      · cases h; exact hx

/-- Every move can be undone, with the same label. -/
theorem weave_back {s t : Setting tip} :
    ((weave tip).quiet s t → (weave tip).quiet t s) ∧
      ∀ l, (weave tip).event s l t → (weave tip).event t l s :=
  ⟨fun h => ⟨h.1.back,h.2.symm⟩,fun _ h => ⟨h.1.back,h.2.symm.imp And.symm And.symm⟩⟩

theorem cell_up (pl : Plain tip) {p q : Nat} (hp : p < 2) :
    One (cell tip e p q) (cell tip e (p+1) q) := ⟨_,over_up (pl.proper e) false hp⟩

theorem cell_up' (pl : Plain tip) {p q : Nat} (hq : q < 2) :
    One (cell tip e p q) (cell tip e p (q+1)) := ⟨_,over_up' (pl.proper e) false hq⟩

/-- Every setting of a corridor can be carried to its middle without leaving the corridor. -/
theorem corridor_middle (pl : Plain tip) {s : Setting tip} (h : place s = .inr e) :
    Drift (weave tip) s (cell tip e 1 1) := by
  obtain ⟨p,q,hp,hq,low,high,es⟩ := place_cell pl h
  subst es
  have at' : ∀ {p q}, 1 ≤ p + q ∧ p + q ≤ 3 ∧ p ≤ 2 ∧ q ≤ 2 → place (cell tip e p q) = .inr e :=
    fun h => cell_place pl h.1 h.2.1 h.2.2.1 h.2.2.2
  have up : ∀ {p q}, p < 2 → 1 ≤ p + q ∧ p + q ≤ 2 ∧ q ≤ 2 →
      (weave tip).quiet (cell tip e p q) (cell tip e (p+1) q) := fun a h =>
    ⟨cell_up pl a,(at' (by omega)).trans (at' (by omega)).symm⟩
  have up' : ∀ {p q}, q < 2 → 1 ≤ p + q ∧ p + q ≤ 2 ∧ p ≤ 2 →
      (weave tip).quiet (cell tip e p q) (cell tip e p (q+1)) := fun a h =>
    ⟨cell_up' pl a,(at' (by omega)).trans (at' (by omega)).symm⟩
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hp with h | h | h <;> rcases hq with h' | h' | h' <;> subst h <;> subst h'
  · omega
  · exact .step (up (by omega) (by omega)) (.stop _)
  · exact .step (up (by omega) (by omega))
      (.step (weave_back.1 (up' (p := 1) (q := 1) (by omega) (by omega))) (.stop _))
  · exact .step (up' (by omega) (by omega)) (.stop _)
  · exact .stop _
  · exact .step (weave_back.1 (up' (p := 1) (q := 1) (by omega) (by omega))) (.stop _)
  · exact .step (up' (by omega) (by omega))
      (.step (weave_back.1 (up (p := 1) (q := 1) (by omega) (by omega))) (.stop _))
  · exact .step (weave_back.1 (up (p := 1) (q := 1) (by omega) (by omega))) (.stop _)
  · omega

/-- **The board is the puzzle.** For a graph without loops, parallel edges and triangles the board
is an exact machine. Its stations are single settings, its corridors are connected, and from every
station exactly the corridors of its edges can be entered. So its plays are the walks of the
graph and every walk can be played. -/
theorem weave_exact (pl : Plain tip) (free : NoTriangle (Joined tip)) :
    Exact (weave tip) (trip tip) place where
  sound _ := trivial
  still h := h.2
  seen := by
    intro s l t ⟨_,h⟩
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨(place_station free).mpr h,k⟩
    · exact Or.inr ⟨h,(place_station free).mpr k⟩
  full := by
    intro s _
    cases s with
    | inl v => exact ⟨⟨diag v,diag_full v⟩,trivial,(place_station free).mpr rfl⟩
    | inr e => exact ⟨cell tip e 1 1,trivial,cell_place pl (by omega) (by omega) (by omega) (by omega)⟩
  joined := by
    intro s t _ _ h
    cases hs : place s with
    | inl v =>
      have a := (place_station free).mp hs
      have b := (place_station free).mp (h.symm.trans hs)
      have : s = t := Subtype.ext (a.trans b.symm)
      subst this; exact .stop _
    | inr e =>
      exact (corridor_middle pl hs).join
        (Drift.back weave_back.1 (corridor_middle pl (h.symm.trans hs)))
  exits := by
    intro s ⟨e,b⟩ t h
    have key : ∃ s t : Setting tip, s.1 = diag (tip e b) ∧ place t = .inr e ∧ One s t := by
      cases b
      · exact ⟨cell tip e 0 0,cell tip e 1 0,over_low _ _ _,
          cell_place pl (by omega) (by omega) (by omega) (by omega),cell_up pl (by omega)⟩
      · exact ⟨cell tip e 2 2,cell tip e 1 2,over_high _ _ _,
          cell_place pl (by omega) (by omega) (by omega) (by omega),(cell_up pl (by omega)).back⟩
    obtain ⟨p,q,hp,hq,one⟩ := key
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨p,q,trivial,trivial,((place_station free).mpr hp).trans h.symm,hq.trans k.symm,one,
        Or.inl ⟨hp,hq⟩⟩
    · exact ⟨q,p,trivial,trivial,hq.trans h.symm,((place_station free).mpr hp).trans k.symm,
        one.back,Or.inr ⟨hq,hp⟩⟩

end

section
variable {V : Type u} {E : Type v} {tip : E → Bool → V} {k : E → Nat} {x y z : V} {e f : E}
variable {b c : Bool} {i j p q : Nat}

/-! ## New states on the moves -/

/-- The states after `k e` new states are put on every move `e`. They are numbered from 0, from
the end `tip e false` on. -/
abbrev CutState (V : Type u) (k : E → Nat) := V ⊕ {q : E × Nat // q.2 < k q.1}

/-- The moves after `k e` new states are put on every move `e`, which makes `k e + 1` moves. -/
abbrev CutMove (k : E → Nat) := {q : E × Nat // q.2 ≤ k q.1}

/-- The states along the move `e`: first its end `tip e false`, then the `k e` new states, then
its end `tip e true`. -/
def spot (tip : E → Bool → V) (k : E → Nat) (e : E) : Nat → CutState V k
  | 0 => .inl (tip e false)
  | p+1 => if h : p < k e then .inr ⟨(e,p),h⟩ else .inl (tip e true)

/-- The ends of the new moves. -/
def cut (tip : E → Bool → V) (k : E → Nat) (q : CutMove k) (b : Bool) : CutState V k :=
  spot tip k q.1.1 (if b then q.1.2 + 1 else q.1.2)

theorem spot_new (h : i < k e) : spot tip k e (i+1) = .inr ⟨(e,i),h⟩ := dif_pos h

theorem spot_last (h : k e ≤ i) : spot tip k e (i+1) = .inl (tip e true) :=
  dif_neg (Nat.not_lt.mpr h)

theorem spot_inr {r : {q : E × Nat // q.2 < k q.1}} (h : spot tip k e p = .inr r) :
    r.1.1 = e ∧ p = r.1.2 + 1 := by
  cases p with
  | zero => cases h
  | succ p =>
    by_cases l : p < k e
    · rw [spot_new l] at h
      cases h; exact ⟨rfl,rfl⟩
    · rw [spot_last (Nat.not_lt.mp l)] at h; cases h

theorem spot_inl {v : V} (h : spot tip k e p = .inl v) :
    (p = 0 ∧ tip e false = v) ∨ (k e + 1 ≤ p ∧ tip e true = v) := by
  cases p with
  | zero => exact Or.inl ⟨rfl,Sum.inl.inj h⟩
  | succ p =>
    by_cases l : p < k e
    · rw [spot_new l] at h; cases h
    · rw [spot_last (Nat.not_lt.mp l)] at h
      exact Or.inr ⟨by omega,Sum.inl.inj h⟩

/-- Two places along a move show the same state only if they are its ends and it is a loop. -/
theorem spot_eq (lt : p < q) (le : q ≤ k e + 1) (h : spot tip k e p = spot tip k e q) :
    p = 0 ∧ q = k e + 1 ∧ tip e false = tip e true := by
  cases hq : spot tip k e q with
  | inr r =>
    have a := spot_inr hq
    have b := spot_inr (h.trans hq)
    omega
  | inl v =>
    rcases spot_inl hq with ⟨a,_⟩ | ⟨a,a'⟩
    · omega
    · rcases spot_inl (h.trans hq) with ⟨b,b'⟩ | ⟨b,_⟩
      · exact ⟨b,by omega,b'.trans a'.symm⟩
      · omega

theorem spot_cut (h : i ≤ k e) : Joined (cut tip k) (spot tip k e i) (spot tip k e (i+1)) :=
  ⟨⟨(e,i),h⟩,false,rfl,rfl⟩

/-- A new state is joined only to the states before and after it. -/
theorem cut_next {r : {q : E × Nat // q.2 < k q.1}} {y : CutState V k}
    (h : Joined (cut tip k) (.inr r) y) :
    y = spot tip k r.1.1 r.1.2 ∨ y = spot tip k r.1.1 (r.1.2+2) := by
  obtain ⟨⟨⟨e,i⟩,le⟩,b,h1,h2⟩ := h
  have h3 := spot_inr h1
  obtain ⟨⟨f,j⟩,lt⟩ := r
  obtain ⟨h3,h4⟩ := h3
  have h3 : f = e := h3
  subst h3
  cases b
  · have h4 : i = j + 1 := h4
    subst h4; exact Or.inr h2.symm
  · have h4 : i + 1 = j + 1 := h4
    have : i = j := by omega
    subst this; exact Or.inl h2.symm

/-- Two old states are never joined if every move has a new state. -/
theorem cut_old (one : ∀ e, 1 ≤ k e) {v w : V} (h : Joined (cut tip k) (.inl v) (.inl w)) :
    False := by
  have key : ∀ q : CutMove k, ∀ v w, cut tip k q false = .inl v → cut tip k q true = .inl w →
      False := by
    intro ⟨⟨e,i⟩,le⟩ v w h1 h2
    have le : i ≤ k e := le
    have := one e
    have h1 : spot tip k e i = .inl v := h1
    have h2 : spot tip k e (i+1) = .inl w := h2
    rcases spot_inl h1 with a | a <;> rcases spot_inl h2 with b | b <;> omega
  obtain ⟨q,b,h1,h2⟩ := h
  cases b
  · exact key q _ _ h1 h2
  · exact key q _ _ h2 h1

/-- With one new state on every move and three on every loop no loops and no parallel moves are
left. -/
theorem cut_plain (one : ∀ e, 1 ≤ k e) (loop : ∀ e, tip e false = tip e true → 3 ≤ k e) :
    Plain (cut tip k) where
  proper := by
    intro ⟨⟨e,i⟩,le⟩ h
    have le : i ≤ k e := le
    have := spot_eq (Nat.lt_succ_self i) (Nat.succ_le_succ le) h
    have := one e
    omega
  single := by
    intro ⟨⟨e,i⟩,le⟩ ⟨⟨f,j⟩,le'⟩ b h1 h2
    have le : i ≤ k e := le
    have le' : j ≤ k f := le'
    have h1 : spot tip k e i = spot tip k f (if b then j+1 else j) := h1
    have h2 : spot tip k e (i+1) = spot tip k f (if !b then j+1 else j) := h2
    have one := one e
    have same : e = f := by
      cases i with
      | zero =>
        rw [spot_new (by omega)] at h2
        exact (spot_inr h2.symm).1
      | succ i =>
        rw [spot_new (by omega)] at h1
        exact (spot_inr h1.symm).1
    subst same
    have no : ∀ p q, p < q → q ≤ k e + 1 → spot tip k e p = spot tip k e q →
        p = 0 ∧ q = k e + 1 ∧ 3 ≤ k e := fun p q lt le h =>
      let ⟨a,b,c⟩ := spot_eq lt le h; ⟨a,b,loop e c⟩
    have ij : i = j := by
      cases b
      · have h1 : spot tip k e i = spot tip k e j := h1
        rcases Nat.lt_trichotomy i j with lt | eq | lt
        · have := no _ _ lt (by omega) h1; omega
        · exact eq
        · have := no _ _ lt (by omega) h1.symm; omega
      · have h1 : spot tip k e i = spot tip k e (j+1) := h1
        have h2 : spot tip k e (i+1) = spot tip k e j := h2
        rcases Nat.lt_trichotomy i j with lt | eq | lt
        · have := no _ _ (show i < j+1 by omega) (by omega) h1
          rcases Nat.lt_or_ge (i+1) j with l | l
          · have := no _ _ l (by omega) h2; omega
          · omega
        · exact eq
        · have := no _ _ (show j < i+1 by omega) (by omega) h2.symm
          rcases Nat.lt_or_ge (j+1) i with l | l
          · have := no _ _ l (by omega) h1.symm; omega
          · omega
    subst ij; rfl

/-- With one new state on every move and three on every loop no triangles are left. -/
theorem cut_free (one : ∀ e, 1 ≤ k e) (loop : ∀ e, tip e false = tip e true → 3 ≤ k e) :
    NoTriangle (Joined (cut tip k)) := by
  have next : ∀ (e : E) (i : Nat) (h : i < k e) (h' : i + 1 < k e) (z : CutState V k),
      Joined (cut tip k) (.inr ⟨(e,i),h⟩) z → Joined (cut tip k) (.inr ⟨(e,i+1),h'⟩) z → False := by
    intro e i h h' z a b
    have no : ∀ p q, p < q → q ≤ k e + 1 → spot tip k e p = spot tip k e q →
        p = 0 ∧ q = k e + 1 ∧ 3 ≤ k e := fun p q lt le h =>
      let ⟨a,b,c⟩ := spot_eq lt le h; ⟨a,b,loop e c⟩
    rcases cut_next a with a | a <;> rcases cut_next b with b | b
    · have := no i (i+1) (by omega) (by omega) (a.symm.trans b); omega
    · have := no i (i+1+2) (by omega) (by omega) (a.symm.trans b); omega
    · have := no (i+1) (i+2) (by omega) (by omega) (b.symm.trans a); omega
    · have := no (i+2) (i+1+2) (by omega) (by omega) (a.symm.trans b); omega
  have two : ∀ (r s : {q : E × Nat // q.2 < k q.1}) (z : CutState V k),
      Joined (cut tip k) (.inr r) (.inr s) → Joined (cut tip k) (.inr r) z →
      Joined (cut tip k) (.inr s) z → False := by
    intro ⟨⟨e,i⟩,h⟩ ⟨⟨f,j⟩,h'⟩ z a b c
    rcases cut_next a with a | a
    · obtain ⟨a1,a2⟩ := spot_inr a.symm
      have a1 : f = e := a1
      have a2 : i = j + 1 := a2
      subst a1; subst a2
      exact next _ _ h' h z c b
    · obtain ⟨a1,a2⟩ := spot_inr a.symm
      have a1 : f = e := a1
      have a2 : i + 2 = j + 1 := a2
      obtain rfl : j = i + 1 := by omega
      subst a1
      exact next _ _ h h' z b c
  intro x y z a b c
  cases x with
  | inl x =>
    cases y with
    | inl y => exact cut_old one a
    | inr y =>
      cases z with
      | inl z => exact cut_old one c
      | inr z => exact two y z _ b (joined_sym _ _ a) (joined_sym _ _ c)
  | inr x =>
    cases y with
    | inr y => exact two x y z a c b
    | inl y =>
      cases z with
      | inl z => exact cut_old one b
      | inr z => exact two x z _ c a (joined_sym _ _ b)

/-- The new move at the end `tip e b` of the old move `e`. -/
def door (k : E → Nat) (e : E) (b : Bool) : CutMove k :=
  ⟨(e,if b then k e else 0),by cases b <;> simp⟩

theorem cut_door (e : E) (b : Bool) : cut tip k (door k e b) b = .inl (tip e b) := by
  cases b
  · rfl
  · exact spot_last (Nat.le_refl _)

theorem door_cut {q : CutMove k} {v : V} (h : cut tip k q b = .inl v) :
    q = door k q.1.1 b ∧ v = tip q.1.1 b := by
  obtain ⟨⟨e,i⟩,le⟩ := q
  have le : i ≤ k e := le
  cases b
  · have h : spot tip k e i = .inl v := h
    rcases spot_inl h with a | a
    · obtain ⟨a,a'⟩ := a; subst a; exact ⟨rfl,a'.symm⟩
    · omega
  · have h : spot tip k e (i+1) = .inl v := h
    rcases spot_inl h with a | a
    · omega
    · obtain ⟨a,a'⟩ := a
      have : i = k e := by omega
      subst this; exact ⟨rfl,a'.symm⟩

variable [DecidableEq V] [DecidableEq E]

/-- The place in the old puzzle: an old state, or the old move to which the new state or the new
move belongs. -/
noncomputable def region (s : Setting (cut tip k)) : V ⊕ E :=
  match place s with
  | .inl (.inl v) => .inl v
  | .inl (.inr q) => .inr q.1.1
  | .inr q => .inr q.1.1

/-- The board of the new graph as a machine for the old puzzle. A move that stays at one old move
is silent. A move between the home of the end `tip e b` and the new move next to it has the label
`(e,b)`. -/
def whole (tip : E → Bool → V) (k : E → Nat) : System (Setting (cut tip k)) (E × Bool) where
  legal _ := True
  quiet s t := One s t ∧ region s = region t
  event s l t := One s t ∧
    ((s.1 = diag (.inl (tip l.1 l.2)) ∧ place t = .inr (door k l.1 l.2)) ∨
      (place s = .inr (door k l.1 l.2) ∧ t.1 = diag (.inl (tip l.1 l.2))))

theorem region_edge {s : Setting (cut tip k)} {q : CutMove k} (h : place s = .inr q) :
    region s = .inr q.1.1 := by unfold region; rw [h]

theorem region_new {s : Setting (cut tip k)} {q} (h : place s = .inl (.inr q)) :
    region s = .inr q.1.1 := by unfold region; rw [h]

theorem region_old {s : Setting (cut tip k)} {v : V} (h : place s = .inl (.inl v)) :
    region s = .inl v := by unfold region; rw [h]

theorem whole_back {s t : Setting (cut tip k)} (h : (whole tip k).quiet s t) :
    (whole tip k).quiet t s := ⟨h.1.back,h.2.symm⟩

/-- The home of an old state is its station, and nothing else is. -/
theorem region_station (free : NoTriangle (Joined (cut tip k))) {s : Setting (cut tip k)} {v : V} :
    region s = .inl v ↔ s.1 = diag (.inl v) := by
  rw [← place_station free]
  constructor
  · intro h
    cases hp : place s with
    | inr q => rw [region_edge hp] at h; cases h
    | inl c =>
      cases c with
      | inr q => rw [region_new hp] at h; cases h
      | inl w => rw [region_old hp] at h; cases h; rfl
  · exact region_old

/-- Every move is silent or passes between an old move and the home of one of its ends. -/
theorem whole_moves (pl : Plain (cut tip k)) (free : NoTriangle (Joined (cut tip k)))
    {s t : Setting (cut tip k)} (h : One s t) :
    (whole tip k).quiet s t ∨ ∃ l, (whole tip k).event s l t := by
  have key : ∀ {s t : Setting (cut tip k)} {q b}, One s t → s.1 = diag (cut tip k q b) →
      place t = .inr q → (region s = region t) ∨
        ∃ e b, s.1 = diag (.inl (tip e b)) ∧ place t = .inr (door k e b) := by
    intro s t q b _ hs ht
    cases hc : cut tip k q b with
    | inl v =>
      obtain ⟨h1,h2⟩ := door_cut hc
      refine Or.inr ⟨q.1.1,b,by rw [hs,hc,h2],?_⟩
      rw [← h1]; exact ht
    | inr r =>
      have := (spot_inr hc).1
      have hs : place s = .inl (.inr r) := (place_station free).mpr (by rw [hs,hc])
      exact Or.inl (by rw [region_new hs,region_edge ht,this])
  rcases weave_moves pl free h with ⟨q,h1,h2⟩ | ⟨⟨q,b⟩,_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
  · exact Or.inl ⟨h,(region_edge h1).trans (region_edge h2).symm⟩
  · rcases key h h1 h2 with a | ⟨e,b,a⟩
    · exact Or.inl ⟨h,a⟩
    · exact Or.inr ⟨(e,b),h,Or.inl a⟩
  · rcases key h.back h2 h1 with a | ⟨e,b,a⟩
    · exact Or.inl ⟨h,a.symm⟩
    · exact Or.inr ⟨(e,b),h,Or.inr a.symm⟩

theorem weave_drift {s t : Setting (cut tip k)} (h : Drift (weave (cut tip k)) s t) :
    Drift (whole tip k) s t := by
  induction h with
  | stop => exact .stop _
  | step c _ ih =>
    refine .step ⟨c.1,?_⟩ ih
    unfold region; rw [c.2]

/-- From every setting on the old move `e` a player can come to one fixed setting without leaving
the move. -/
theorem region_base (pl : Plain (cut tip k)) (free : NoTriangle (Joined (cut tip k))) (e : E)
    {s : Setting (cut tip k)} (h : region s = .inr e) :
    Drift (whole tip k) s (cell (cut tip k) (door k e false) 1 1) := by
  have ex := weave_exact pl free
  have edge : ∀ i (le : i ≤ k e) (s : Setting (cut tip k)), place s = .inr ⟨(e,i),le⟩ →
      Drift (whole tip k) s (cell (cut tip k) (door k e false) 1 1) := by
    intro i
    induction i with
    | zero => intro le s h; exact weave_drift (corridor_middle pl h)
    | succ i ih =>
      intro le s h
      have hc : spot tip k e (i+1) = .inr ⟨(e,i),le⟩ := spot_new le
      obtain ⟨a,b,_,_,ha,hb,c⟩ := ex.exits (s := .inr ⟨(e,i+1),le⟩) (l := (⟨(e,i+1),le⟩,false))
        (t := .inl (spot tip k e (i+1))) (Or.inr ⟨rfl,rfl⟩)
      obtain ⟨a',b',_,_,ha',hb',c'⟩ := ex.exits (s := .inl (spot tip k e (i+1)))
        (l := (⟨(e,i),Nat.le_of_lt le⟩,true)) (t := .inr ⟨(e,i),Nat.le_of_lt le⟩)
        (Or.inl ⟨rfl,rfl⟩)
      have mid : b = a' := Subtype.ext
        (((place_station free).mp hb).trans ((place_station free).mp ha').symm)
      subst mid
      have rb : region b = .inr e := region_new (hb.trans (congrArg Sum.inl hc))
      exact (weave_drift (ex.joined trivial trivial (h.trans ha.symm))).join
        (.step ⟨c.1,(region_edge ha).trans rb.symm⟩
          (.step ⟨c'.1,rb.trans (region_edge hb').symm⟩ (ih _ _ hb')))
  cases hp : place s with
  | inr q =>
    have := (region_edge hp).symm.trans h
    obtain ⟨⟨f,i⟩,le⟩ := q
    cases this
    exact edge i le s hp
  | inl c =>
    cases c with
    | inl v => rw [region_old hp] at h; cases h
    | inr q =>
      have := (region_new hp).symm.trans h
      obtain ⟨⟨f,i⟩,lt⟩ := q
      cases this
      have hc : spot tip k f (i+1) = .inr ⟨(f,i),lt⟩ := spot_new lt
      obtain ⟨a',b',_,_,ha',hb',c'⟩ := ex.exits (s := .inl (spot tip k f (i+1)))
        (l := (⟨(f,i),Nat.le_of_lt lt⟩,true)) (t := .inr ⟨(f,i),Nat.le_of_lt lt⟩)
        (Or.inl ⟨rfl,rfl⟩)
      have mid : s = a' := Subtype.ext
        (((place_station free).mp hp).trans ((place_station free).mp (ha'.trans (congrArg Sum.inl hc))).symm)
      subst mid
      exact .step ⟨c'.1,h.trans (region_edge hb').symm⟩ (edge i _ _ hb')

/-- If the new graph has no loops, parallel moves and triangles then its board is an exact machine
for the old puzzle. -/
theorem cut_exact (pl : Plain (cut tip k)) (free : NoTriangle (Joined (cut tip k))) :
    Exact (whole tip k) (trip tip) region where
  sound _ := trivial
  still h := h.2
  seen := by
    intro s l t ⟨_,h⟩
    rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact Or.inl ⟨(region_station free).mpr h,region_edge h'⟩
    · exact Or.inr ⟨region_edge h,(region_station free).mpr h'⟩
  full := by
    intro s _
    cases s with
    | inl v => exact ⟨⟨diag (.inl v),diag_full _⟩,trivial,(region_station free).mpr rfl⟩
    | inr e =>
      exact ⟨cell (cut tip k) (door k e false) 1 1,trivial,
        region_edge (cell_place pl (by omega) (by omega) (by omega) (by omega))⟩
  joined := by
    intro s t _ _ h
    cases hs : region s with
    | inl v =>
      have a := (region_station free).mp hs
      have b := (region_station free).mp (h.symm.trans hs)
      have : s = t := Subtype.ext (a.trans b.symm)
      subst this; exact .stop _
    | inr e =>
      exact (region_base pl free e hs).join
        (Drift.back whole_back (region_base pl free e (h.symm.trans hs)))
  exits := by
    intro s ⟨e,b⟩ t h
    obtain ⟨p,q,_,_,hp,hq,c⟩ := (weave_exact pl free).exits (s := .inl (.inl (tip e b)))
      (l := (door k e b,b)) (t := .inr (door k e b)) (Or.inl ⟨by rw [cut_door],rfl⟩)
    have hp' := (place_station free).mp hp
    rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact ⟨p,q,trivial,trivial,(region_old hp).trans h.symm,(region_edge hq).trans h'.symm,c.1,
        Or.inl ⟨hp',hq⟩⟩
    · exact ⟨q,p,trivial,trivial,(region_edge hq).trans h.symm,(region_old hp).trans h'.symm,
        c.1.back,Or.inr ⟨hq,hp'⟩⟩

/-- **Every puzzle has such a board**, also with loops and parallel moves. One new state on every
move and three on every loop are enough. The board of the new graph is then exact for the old
puzzle. -/
theorem every_puzzle (one : ∀ e, 1 ≤ k e) (loop : ∀ e, tip e false = tip e true → 3 ≤ k e) :
    Exact (whole tip k) (trip tip) region :=
  cut_exact (cut_plain one loop) (cut_free one loop)

/-! ## Distances after new states are put on the moves -/

/-- How far the place `p` on a move with `m` new states is from the end `c`. -/
def off (m : Nat) (c : Bool) (p : Nat) : Nat := if c then m + 1 - p else p

omit [DecidableEq V] [DecidableEq E] in
theorem ride_hop {m : Nat} {u v : V} {d : Nat} (h : Ride tip u v d) :
    Hop (Joined (cut tip fun _ => m)) (.inl u) (.inl v) ((m+1)*d) := by
  have run : ∀ e n i, i + n ≤ m + 1 → Hop (Joined (cut tip fun _ => m)) (spot tip (fun _ => m) e i)
      (spot tip (fun _ => m) e (i+n)) n := by
    intro e n
    induction n with
    | zero => intro i _; exact .stay _
    | succ n ih =>
      intro i le
      have := ih (i+1) (by omega)
      rw [show i+1+n = i+(n+1) by omega] at this
      exact .step (spot_cut (k := fun _ => m) (show i ≤ m by omega)) this
  have pass : ∀ e, Hop (Joined (cut tip fun _ => m)) (.inl (tip e false)) (.inl (tip e true)) (m+1) := by
    intro e
    have := run e (m+1) 0 (by omega)
    rw [Nat.zero_add,spot_last (Nat.le_refl _)] at this
    exact this
  induction h with
  | stay => exact .stay _
  | @through w n e b _ ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    refine Hop.join ?_ ih
    cases b
    · exact pass e
    · exact (pass e).back joined_sym

omit [DecidableEq V] [DecidableEq E] in
theorem hop_ride {m n : Nat} {v : V} {x y : CutState V fun _ : E => m}
    (h : Hop (Joined (cut tip fun _ => m)) x y n) : y = .inl v →
    (∀ u, x = .inl u → ∃ d, Ride tip u v d ∧ (m+1)*d ≤ n) ∧
      ∀ e p, p ≤ m + 1 → x = spot tip (fun _ => m) e p →
        ∃ c d, Ride tip (tip e c) v d ∧ (m+1)*d + off m c p ≤ n := by
  have known : ∀ {n} {x : CutState V fun _ : E => m},
      (∃ e p, p ≤ m + 1 ∧ x = spot tip (fun _ => m) e p ∧
        ∃ c d, Ride tip (tip e c) v d ∧ (m+1)*d + off m c p ≤ n) →
      (∀ u, x = .inl u → ∃ d, Ride tip u v d ∧ (m+1)*d ≤ n) := by
    intro n x ⟨e,p,le,hx,c,d,r,h⟩ u hu
    have across : ∀ b, tip e b = u → off m b p = 0 → off m (!b) p = m + 1 →
        ∃ d, Ride tip u v d ∧ (m+1)*d ≤ n := by
      intro b hb h0 h1
      by_cases q : c = b
      · subst q; rw [← hb]; exact ⟨d,r,by omega⟩
      · have : c = !b := by cases b <;> cases c <;> simp_all
        subst this
        rw [← hb]
        exact ⟨d+1,.through e b r,by rw [Nat.mul_succ]; omega⟩
    rcases spot_inl (hx.symm.trans hu) with ⟨a,a'⟩ | ⟨a,a'⟩
    · exact across false a' (by simp [off,a]) (by simp [off,a])
    · have : p = m + 1 := Nat.le_antisymm le a
      exact across true a' (by simp [off,this]) (by simp [off,this])
  have spread : ∀ {n} {x : CutState V fun _ : E => m},
      (∀ u, x = .inl u → ∃ d, Ride tip u v d ∧ (m+1)*d ≤ n) →
      (∀ r, x = .inr r → ∃ c d, Ride tip (tip r.1.1 c) v d ∧ (m+1)*d + off m c (r.1.2+1) ≤ n) →
      ∀ e p, p ≤ m + 1 → x = spot tip (fun _ => m) e p →
        ∃ c d, Ride tip (tip e c) v d ∧ (m+1)*d + off m c p ≤ n := by
    intro n x old new e p le hx
    cases h : x with
    | inl u =>
      obtain ⟨d,r,hd⟩ := old u h
      rcases spot_inl (hx.symm.trans h) with ⟨a,a'⟩ | ⟨a,a'⟩
      · exact ⟨false,d,a' ▸ r,by simp [off,a]; exact hd⟩
      · have : p = m + 1 := Nat.le_antisymm le a
        exact ⟨true,d,a' ▸ r,by simp [off,this]; exact hd⟩
    | inr r =>
      obtain ⟨a,a'⟩ := spot_inr (hx.symm.trans h)
      obtain ⟨c,d,r',hd⟩ := new r h
      subst a; subst a'
      exact ⟨c,d,r',hd⟩
  induction h with
  | stay x =>
    intro hx
    have old : ∀ u, x = .inl u → ∃ d, Ride tip u v d ∧ (m+1)*d ≤ 0 := by
      intro u hu
      cases hu.symm.trans hx
      exact ⟨0,.stay _,Nat.le_refl _⟩
    exact ⟨old,spread old fun r hr => by cases hr.symm.trans hx⟩
  | @step x y z n g _ ih =>
    intro hz
    obtain ⟨_,ih⟩ := ih hz
    obtain ⟨⟨⟨e,i⟩,le⟩,b,hx,hy⟩ := g
    have le : i ≤ m := le
    have here : ∃ p, p ≤ m + 1 ∧ x = spot tip (fun _ => m) e p ∧
        ∃ c d, Ride tip (tip e c) v d ∧ (m+1)*d + off m c p ≤ n + 1 := by
      cases b
      · obtain ⟨c,d,r,h⟩ := ih e (i+1) (by omega) hy.symm
        exact ⟨i,by omega,hx.symm,c,d,r,by cases c <;> simp [off] at h ⊢ <;> omega⟩
      · obtain ⟨c,d,r,h⟩ := ih e i (by omega) hy.symm
        exact ⟨i+1,by omega,hx.symm,c,d,r,by cases c <;> simp [off] at h ⊢ <;> omega⟩
    obtain ⟨p,lp,hp,rest⟩ := here
    have old := known ⟨e,p,lp,hp,rest⟩
    refine ⟨old,spread old ?_⟩
    intro r hr
    obtain ⟨a,a'⟩ := spot_inr (hp.symm.trans hr)
    subst a; subst a'
    exact rest

omit [DecidableEq V] [DecidableEq E] in
/-- With `m` new states on every move all distances between old states are `m + 1` times as
long. -/
theorem cut_far (m : Nat) (u v : V) (N : Nat) :
    Least (Hop (Joined (cut tip fun _ => m)) (.inl u) (.inl v)) N ↔
      ∃ d, Least (Ride tip u v) d ∧ N = (m+1)*d := by
  constructor
  · intro ⟨h,low⟩
    obtain ⟨d,r,le⟩ := (hop_ride h rfl).1 u rfl
    have up : ∀ d', Ride tip u v d' → N ≤ (m+1)*d' := fun d' h => low _ (ride_hop h)
    have eq : N = (m+1)*d := Nat.le_antisymm (up d r) le
    exact ⟨d,⟨r,fun d' h => Nat.le_of_mul_le_mul_left (eq ▸ up d' h) (Nat.succ_pos m)⟩,eq⟩
  · intro ⟨d,⟨r,low⟩,e⟩
    subst e
    refine ⟨ride_hop r,fun n h => ?_⟩
    obtain ⟨d',r',le⟩ := (hop_ride h rfl).1 u rfl
    exact Nat.le_trans (Nat.mul_le_mul_left _ (low _ r')) le

/-- **The price after the change**, with posts inside the rows. With `m` new states on every move
two states at distance `d` are exactly `4(m+1)d` changes apart. -/
theorem cut_price (m : Nat) (u v : V) (N : Nat) :
    Least (fun n => ∃ w, Walk (bits (FullBoard (Joined (cut tip fun _ => m)))) (diag (.inl u)) w
      (diag (.inl v)) ∧ w.length = n) N ↔ ∃ d, Least (Ride tip u v) d ∧ N = 4*((m+1)*d) := by
  rw [full_distance joined_sym]
  constructor
  · intro ⟨n,h,e⟩
    obtain ⟨d,h,e'⟩ := (cut_far m u v n).mp h
    exact ⟨d,h,by rw [e,e']⟩
  · intro ⟨d,h,e⟩
    exact ⟨_,(cut_far m u v _).mpr ⟨d,h,rfl⟩,e⟩

/-- The same on the crossing board. Two different states at distance `d` are exactly
`2(m+1)d+2` changes apart. -/
theorem cut_price_crossing (m : Nat) {u v : V} (ne : u ≠ v) (N : Nat) :
    Least (fun n => ∃ w, Walk (bits (Board (Joined (cut tip fun _ => m)))) (diag (.inl u)) w
      (diag (.inl v)) ∧ w.length = n) N ↔ ∃ d, Least (Ride tip u v) d ∧ N = 2*((m+1)*d)+2 := by
  rw [board_distance joined_sym fun e => ne (Sum.inl.inj e)]
  constructor
  · intro ⟨n,h,e⟩
    obtain ⟨d,h,e'⟩ := (cut_far m u v n).mp h
    exact ⟨d,h,by rw [e,e']⟩
  · intro ⟨d,h,e⟩
    exact ⟨_,(cut_far m u v _).mpr ⟨d,h,rfl⟩,e⟩

/-- **One new state on every move.** Two states at distance `d` are `8d` changes apart with posts
inside the rows, and `4d+2` without these posts if they are different. -/
theorem one_each {u v : V} {d : Nat} (h : Least (Ride tip u v) d) :
    Least (fun n => ∃ w, Walk (bits (FullBoard (Joined (cut tip fun _ => 1)))) (diag (.inl u)) w
      (diag (.inl v)) ∧ w.length = n) (8*d) ∧
    (u ≠ v → Least (fun n => ∃ w, Walk (bits (Board (Joined (cut tip fun _ => 1)))) (diag (.inl u)) w
      (diag (.inl v)) ∧ w.length = n) (4*d+2)) :=
  ⟨(cut_price 1 u v _).mpr ⟨d,h,by omega⟩,fun ne =>
    (cut_price_crossing 1 ne _).mpr ⟨d,h,by omega⟩⟩

omit [DecidableEq V] [DecidableEq E] in
/-- **Bars.** With `m` new states on each of `q` moves a puzzle with `p` states needs `p + q m`
bars in each row. -/
theorem cut_bars (m : Nat) {p q : Nat} (states : Number (fun _ : V => True) p)
    (moves : Number (fun _ : E => True) q) :
    Number (fun _ : CutState V (fun _ : E => m) => True) (p + q*m) := by
  have fin : Number (fun i => i < m) m :=
    ⟨List.range m,List.nodup_range m,List.length_range m,fun _ => List.mem_range⟩
  obtain ⟨r,nr,lr,hr⟩ := fin
  have new : Number (fun x : E × Nat => ∃ e, True ∧ x ∈ r.map fun i => (e,i)) (q*m) := by
    refine moves.bind (fun e _ => ⟨?_,by rw [List.length_map,lr]⟩) ?_
    · exact List.pairwise_map.mpr (nr.imp fun ne h => ne (congrArg Prod.snd h))
    · intro a b x _ _ h h'
      obtain ⟨_,_,h⟩ := List.mem_map.mp h
      obtain ⟨_,_,h'⟩ := List.mem_map.mp h'
      exact congrArg Prod.fst (h.trans h'.symm)
  obtain ⟨l,nl,ll,hl⟩ := states
  obtain ⟨l',nl',ll',hl'⟩ := new
  have small : ∀ x, x ∈ l' → x.2 < m := by
    intro x hx
    obtain ⟨e,_,h⟩ := (hl' x).mp hx
    obtain ⟨i,hi,h⟩ := List.mem_map.mp h
    rw [← h]; exact (hr i).mp hi
  refine ⟨l.map .inl ++ l'.attach.map fun x => .inr ⟨x.1,small _ x.2⟩,?_,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
    · exact List.pairwise_map.mpr (nl.imp fun ne h => ne (Sum.inl.inj h))
    · refine List.pairwise_map.mpr ?_
      have : (l'.attach.map Subtype.val).Nodup := by rw [List.attach_map_subtype_val]; exact nl'
      refine (List.pairwise_map.mp this).imp ?_
      intro a b ne h
      have := Sum.inr.inj h
      exact ne (Subtype.mk.inj this)
    · intro a ha b hb e
      obtain ⟨_,_,h⟩ := List.mem_map.mp ha
      obtain ⟨_,_,h'⟩ := List.mem_map.mp hb
      rw [← h,← h'] at e; cases e
  · rw [List.length_append,List.length_map,List.length_map,List.length_attach,ll,ll']
  · intro x
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    rw [List.mem_append]
    cases x with
    | inl v => exact Or.inl (List.mem_map.mpr ⟨v,(hl v).mpr trivial,rfl⟩)
    | inr x =>
      have hx : x.1 ∈ l' := (hl' _).mpr ⟨x.1.1,trivial,List.mem_map.mpr ⟨x.1.2,(hr _).mpr x.2,rfl⟩⟩
      exact Or.inr (List.mem_map.mpr ⟨⟨x.1,hx⟩,List.mem_attach _ _,rfl⟩)

end

end WeaveBoard
