-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Two dials play seven rooms, and no machine with a slider does

A machine has two moving parts. Each part is a dial with clicks on a circle or a slider with places on
a line. A setting is a pair of places. Any settings may be forbidden, and any single steps between
allowed settings may be blocked. This is what pins, walls and fingers between the two parts can do. A
window shows a name for every setting. The same name may be shown at many settings that lie far apart.

The machine plays a puzzle if its names are the positions of the puzzle and the following holds after
every play. The name can only change along a move of the puzzle. For every move of the puzzle the player
can go on without any other change of the name until that move happens. This is `Machine.Plays`.

## Main statements

* `seven_rooms_need_two_dials`. Take seven rooms and let every two of them be joined. No machine with
  two sliders, and none with a dial and a slider, plays this puzzle. This holds for every number of
  places, every choice of forbidden settings and steps, and every window.
* `seven_rooms_on_two_dials`. Two dials with four and six clicks play it. Nothing is forbidden, and each
  name is shown on one connected set of settings.
* `eight_rooms_need_more`. Eight rooms joined two by two are not played by any machine with two parts,
  again with any size, any rules and any window.
* `no_slider_machine` and `no_two_part_machine`. The same for every puzzle in which each position has at
  least six neighbors, or at least seven.
* `Machine.five_at_most` and `Machine.six_at_most`. The facts behind them: some setting that can be
  reached has at most five different next names if one part is a slider, and at most six for two dials.
* `four_rooms_on_two_sliders` and `six_rooms_on_two_sliders`. Two sliders with three places each play
  four rooms. With a window that shows names twice, two sliders with six and eight places play six rooms.
  So seven is the exact number.

In a machine with a dial and a slider the slider is called the second part. A ring that slides and turns
on a fixed post is the case of a dial and a slider. Its two coordinates are
the turn and the height.

## The proof

Draw the settings as the cells of a grid on a torus. Settings that show one name and hang together form a
region. Every region touches at least six others. Euler's count says that this is too much. The usual
count needs a drawing. Here it is done on the grid itself.

1. In each region take a tree of steps that leads to one chosen cell (`forest`). Blocked cells join some
   region. For each pair of touching regions take one step between them, a door (`Doors`).
2. Cut every square of the grid into two triangles. Join two triangles when their common side is neither
   in a tree nor a door. The number of pieces is at least the number of triangles minus the number of
   sides that were used for joining (`pieces`).
3. The boundary of a piece passes every cell an even number of times (`six_even`, `even_region`). A tree
   has no such boundary, and two different regions share only one door. So each piece has at least three
   doors on its boundary (`three_doors`).
4. Each door is on the boundary of at most two pieces. So three times the number of pieces is at most
   twice the number of doors. On the torus this gives at most three doors for each region
   (`few_doors`). For the ring one row of the torus is pressed to a point (`pinch`, `ring`), and the
   count is strictly better. Two sliders are a ring of settings in which the last click of the dial does
   not lead back to the first.

## What is written only

The step from solid parts to click tables is a written proof in research/universal/two_dials.md: two
solid shafts with fingers in several layers produce any click table, and every continuous motion of them
rounds to legal single steps. The same note treats rules without clicks, where the positions of the two
parts are any sets in the rectangle, ring or torus. It also shows that finitely many regions are needed.
With infinitely many ever smaller regions two sliders would play seven rooms. The theorem that two dials
play exactly the graphs that fit on a torus, and a machine with a slider only planar ones when each name
has one place, is written there and not in Lean.

## Earlier results

That seven regions of a torus can touch two by two, and not more, is due to Heawood (1890). That every
finite planar graph without loops and double edges has a vertex with at most five neighbors is Euler's
count. A window that repeats names turns a puzzle graph into what is called a planar emulator of it
(Fellows; Rieck and Yamashita, https://arxiv.org/abs/0812.3700; Chimani, Derka, Hlineny and Klusacek,
https://arxiv.org/abs/1107.0176). In this library `five_regions` in OneKey.lean shows that five connected
regions of the plane grid cannot be joined two by two, and `three_needed` in TwoPositions.lean that a
third bar with two places does not help for three houses and three wells. Both have one region for each
name. `one_maze` in OneMaze.lean plays every finite graph with three bars.

The file is self-contained and uses no library.
-/
namespace TwoDials

/-! ## Sums over lists -/

section Sums
variable {α β : Type}

/-- The sum of `f` over a list. -/
def sm (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => f x + sm f l

theorem sm_congr {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → sm f l = sm g l
  | [], _ => rfl
  | x :: l, h => by
    simp only [sm]
    rw [h x (List.mem_cons_self _ _), sm_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem sm_add (f g : α → Nat) : ∀ l : List α, sm (fun x => f x + g x) l = sm f l + sm g l
  | [] => rfl
  | x :: l => by simp only [sm, sm_add f g l]; omega

theorem sm_le {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → sm f l ≤ sm g l
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have h1 := h x (List.mem_cons_self _ _)
    have h2 := sm_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [sm]; omega

theorem sm_zero : ∀ l : List α, sm (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by simp only [sm, sm_zero l]

theorem sm_const (k : Nat) : ∀ l : List α, sm (fun _ => k) l = k * l.length
  | [] => rfl
  | _ :: l => by simp only [sm, sm_const k l, List.length_cons, Nat.mul_succ]; omega

theorem sm_swap (f : α → β → Nat) (m : List β) : ∀ l : List α,
    sm (fun x => sm (f x) m) l = sm (fun y => sm (fun x => f x y) l) m
  | [] => by simp only [sm, sm_zero]
  | x :: l => by simp only [sm, sm_swap f m l, sm_add]

/-- The sum of even numbers is even. -/
theorem sm_even {f : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x % 2 = 0) → sm f l % 2 = 0
  | [], _ => rfl
  | x :: l, h => by
    have h1 := h x (List.mem_cons_self _ _)
    have h2 := sm_even (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [sm]; omega

theorem sm_none {f : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = 0) : sm f l = 0 := by
  rw [sm_congr h, sm_zero]

/-- A sum with one term that is not zero. -/
theorem sm_one {f : α → Nat} {x : α} : ∀ {l : List α}, l.Nodup → x ∈ l →
    (∀ y ∈ l, y ≠ x → f y = 0) → sm f l = f x
  | [], _, h, _ => absurd h (List.not_mem_nil _)
  | y :: l, nd, hx, h => by
    have ⟨ny, nl⟩ := List.nodup_cons.1 nd
    simp only [sm]
    rcases List.mem_cons.1 hx with e | hx
    · subst e
      rw [sm_none (l := l)]
      · rfl
      · intro z hz
        exact h z (List.mem_cons_of_mem _ hz) fun e => ny (by rw [← e]; exact hz)
    · rw [h y (List.mem_cons_self _ _) fun e => ny (by rw [e]; exact hx),
        sm_one nl hx fun z hz => h z (List.mem_cons_of_mem _ hz)]
      omega

/-- The number one if `p` holds and zero otherwise. -/
def one (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem one_pos {p : Prop} [Decidable p] (h : p) : one p = 1 := if_pos h
theorem one_neg {p : Prop} [Decidable p] (h : ¬ p) : one p = 0 := if_neg h
theorem one_le (p : Prop) [Decidable p] : one p ≤ 1 := by unfold one; split <;> omega

theorem sm_filter (p : α → Prop) [DecidablePred p] (f : α → Nat) : ∀ l : List α,
    sm f (l.filter p) = sm (fun x => one (p x) * f x) l
  | [] => rfl
  | x :: l => by
    by_cases h : p x
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [sm, sm_filter p f l, one_pos h]; omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [sm, sm_filter p f l, one_neg h]; omega

theorem length_filter (p : α → Prop) [DecidablePred p] (l : List α) :
    (l.filter p).length = sm (fun x => one (p x)) l := by
  have := sm_const 1 (l.filter p)
  rw [Nat.one_mul] at this
  rw [← this, sm_filter]
  exact sm_congr fun x _ => by omega

/-- In a list without repetition at most one entry equals `x`. -/
theorem sm_eq_le [DecidableEq α] (x : α) : ∀ {l : List α}, l.Nodup →
    sm (fun y => one (x = y)) l ≤ 1 := by
  intro l nd
  by_cases h : x ∈ l
  · rw [sm_one nd h fun y _ hy => one_neg fun e => hy e.symm]; exact one_le _
  · rw [sm_none fun y hy => one_neg fun e => h (by rw [e]; exact hy)]; omega

theorem nodup_filter (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup :=
  List.Pairwise.sublist (List.filter_sublist l) h

/-- A list without repetition is no longer than a list that contains it. -/
theorem length_le [DecidableEq α] : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, nd, h => by
    have ⟨nx, nl⟩ := List.nodup_cons.1 nd
    have hx := h x (List.mem_cons_self _ _)
    have := length_le (l := l) (m := m.erase x) nl fun y hy =>
      (List.mem_erase_of_ne fun e => nx (by rw [← e]; exact hy)).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < m.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- Taking a list without repetition out of a list that contains it. -/
theorem length_out [DecidableEq α] {l m : List α} (nl : l.Nodup)
    (h : ∀ x ∈ l, x ∈ m) : l.length + (m.filter fun x => x ∉ l).length ≤ m.length := by
  have h1 : l.length ≤ (m.filter fun x => x ∈ l).length :=
    length_le nl fun x hx => List.mem_filter.2 ⟨h x hx, by simpa using hx⟩
  rw [length_filter] at h1 ⊢
  have h2 : sm (fun x => one (x ∈ l)) m + sm (fun x => one (x ∉ l)) m = m.length := by
    rw [← sm_add, sm_congr (g := fun _ => 1), sm_const, Nat.one_mul]
    intro x _
    by_cases k : x ∈ l
    · rw [one_pos k, one_neg (not_not_intro k)]
    · rw [one_neg k, one_pos k]
  omega

/-- If every entry of `l` has a partner in `m` and no partner serves two entries, then `m` is at
    least as long as `l`. -/
theorem length_le_of_partner [DecidableEq β] {l : List α} {m : List β} (φ : β → α → Prop)
    (nl : l.Nodup) (h : ∀ x ∈ l, ∃ y ∈ m, φ y x)
    (one : ∀ {y x x'}, y ∈ m → φ y x → φ y x' → x = x') : l.length ≤ m.length := by
  have key : ∃ k : List β, k.length = l.length ∧ k.Nodup ∧ ∀ y ∈ k, y ∈ m ∧ ∃ x ∈ l, φ y x := by
    induction l with
    | nil => exact ⟨[], rfl, List.Pairwise.nil, fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons x l ih =>
      have ⟨nx, nl'⟩ := List.nodup_cons.1 nl
      obtain ⟨k, e, nk, hk⟩ := ih nl' fun z hz => h z (List.mem_cons_of_mem _ hz)
      obtain ⟨y, hy, hx⟩ := h x (List.mem_cons_self _ _)
      refine ⟨y :: k, by simp only [List.length_cons, e], List.nodup_cons.2 ⟨fun hk' => ?_, nk⟩, ?_⟩
      · obtain ⟨_, x', hx', p⟩ := hk y hk'
        exact nx (by rw [one hy hx p]; exact hx')
      · intro z hz
        rcases List.mem_cons.1 hz with e | hz
        · exact ⟨by rw [e]; exact hy, x, List.mem_cons_self _ _, by rw [e]; exact hx⟩
        · obtain ⟨a, x', b, c⟩ := hk z hz
          exact ⟨a, x', List.mem_cons_of_mem _ b, c⟩
  obtain ⟨k, e, nk, hk⟩ := key
  rw [← e]
  exact length_le nk fun y hy => (hk y hy).1

end Sums

/-! ## Pieces of a surface

Cut a surface into cells, edges and faces. Every edge has two ends, which are cells, and two sides,
which are faces. The next lemma counts the pieces into which the surface falls when one may only
pass from face to face across a given list of edges. -/

section Pieces
variable {F : Type} [DecidableEq F]

/-- Start with single faces and join the two faces of every pair in the list `L`. The number of
    pieces drops by at most one for each pair. `cls` gives the piece of a face, and `R` lists one
    face for each piece. -/
theorem pieces (Fs : List F) (nd : Fs.Nodup) : ∀ L : List (F × F), (∀ q ∈ L, q.1 ∈ Fs ∧ q.2 ∈ Fs) →
    ∃ (cls : F → F) (R : List F), R.Nodup ∧ (∀ f ∈ Fs, cls f ∈ R) ∧ (∀ r ∈ R, r ∈ Fs ∧ cls r = r) ∧
      (∀ q ∈ L, cls q.1 = cls q.2) ∧ Fs.length ≤ R.length + L.length
  | [], _ => ⟨id, Fs, nd, fun _ h => h, fun _ h => ⟨h, rfl⟩,
      fun _ h => absurd h (List.not_mem_nil _), Nat.le_refl _⟩
  | (x, y) :: L, hL => by
    obtain ⟨cls, R, nR, h1, h2, h3, h4⟩ := pieces Fs nd L fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hx := (hL _ (List.mem_cons_self _ _)).1
    have hy := (hL _ (List.mem_cons_self _ _)).2
    simp only at hx hy
    by_cases e : cls x = cls y
    · refine ⟨cls, R, nR, h1, h2, ?_, by simp only [List.length_cons]; omega⟩
      intro q hq
      rcases List.mem_cons.1 hq with k | hq
      · rw [k]; exact e
      · exact h3 q hq
    · refine ⟨fun f => if cls f = cls y then cls x else cls f, R.erase (cls y), ?_, ?_, ?_, ?_, ?_⟩
      · exact List.Pairwise.sublist (List.erase_sublist _ _) nR
      · intro f hf
        dsimp only
        split
        · exact (List.mem_erase_of_ne e).2 (h1 x hx)
        · rename_i k
          exact (List.mem_erase_of_ne k).2 (h1 f hf)
      · intro r hr
        have hr' := List.mem_of_mem_erase hr
        have ne : r ≠ cls y := by
          intro k
          rw [k] at hr
          exact (List.Nodup.not_mem_erase nR) hr
        refine ⟨(h2 r hr').1, ?_⟩
        dsimp only
        rw [(h2 r hr').2, if_neg ne]
      · intro q hq
        dsimp only
        rcases List.mem_cons.1 hq with k | hq
        · rw [k, if_neg e, if_pos rfl]
        · rw [h3 q hq]
      · rw [List.length_erase_of_mem (h1 y hy)]
        have := List.length_pos_of_mem (h1 y hy)
        simp only [List.length_cons]; omega

end Pieces

/-! ## Few touching pairs on a surface -/

/-- A surface that is cut into cells, edges and faces. `even` says that around each cell a set of
    faces is entered as often as it is left. `joined` says that the surface is in one piece. -/
structure Surface (C E F : Type) [DecidableEq C] [DecidableEq E] [DecidableEq F] where
  cells : List C
  edges : List E
  faces : List F
  a : E → C
  b : E → C
  l : E → F
  r : E → F
  nc : cells.Nodup
  ne : edges.Nodup
  nf : faces.Nodup
  ha : ∀ e ∈ edges, a e ∈ cells
  hb : ∀ e ∈ edges, b e ∈ cells
  hl : ∀ e ∈ edges, l e ∈ faces
  hr : ∀ e ∈ edges, r e ∈ faces
  even : ∀ (g : F → Bool) (p : C),
    sm (fun e => (one (a e = p) + one (b e = p)) * one (g (l e) ≠ g (r e))) edges % 2 = 0
  joined : ∀ g : F → Bool, (∀ e ∈ edges, g (l e) = g (r e)) →
    ∀ f ∈ faces, ∀ f' ∈ faces, g f = g f'

section Count
variable {C E F : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F] (S : Surface C E F)

/-- A forest on the cells. Every cell that is not its own `home` has an edge `up` to a cell of smaller
    `rank` with the same home. The cells with the same home form one region. -/
structure Forest where
  home : C → C
  rank : C → Nat
  up : C → E
  root : ∀ p ∈ S.cells, home p ∈ S.cells ∧ home (home p) = home p
  mem : ∀ p ∈ S.cells, home p ≠ p → up p ∈ S.edges
  ends : ∀ p ∈ S.cells, home p ≠ p →
    (S.a (up p) = p ∧ rank (S.b (up p)) < rank p ∧ home (S.b (up p)) = home p) ∨
    (S.b (up p) = p ∧ rank (S.a (up p)) < rank p ∧ home (S.a (up p)) = home p)

/-- The cells that are their own home, one for each region. -/
def Forest.roots {S : Surface C E F} (T : Forest S) : List C := S.cells.filter fun p => T.home p = p

/-- A set of touching pairs of regions, each given by one edge. No pair is listed twice. -/
structure Doors {S : Surface C E F} (T : Forest S) where
  list : List E
  nd : list.Nodup
  mem : ∀ e ∈ list, e ∈ S.edges
  cross : ∀ e ∈ list, T.home (S.a e) ≠ T.home (S.b e)
  once : ∀ e ∈ list, ∀ f ∈ list,
    (T.home (S.a e) = T.home (S.a f) ∧ T.home (S.b e) = T.home (S.b f)) ∨
    (T.home (S.a e) = T.home (S.b f) ∧ T.home (S.b e) = T.home (S.a f)) → e = f

variable {S}

/-- Around a whole region a set of faces is entered as often as it is left. -/
theorem even_region (g : F → Bool) (q : C → Prop) [DecidablePred q] :
    sm (fun e => (one (q (S.a e)) + one (q (S.b e))) * one (g (S.l e) ≠ g (S.r e))) S.edges % 2 = 0 := by
  have h : sm (fun p => sm (fun e => (one (S.a e = p) + one (S.b e = p)) *
      one (g (S.l e) ≠ g (S.r e))) S.edges) (S.cells.filter q) % 2 = 0 :=
    sm_even fun p _ => S.even g p
  rw [sm_swap] at h
  rw [← h]
  congr 1
  apply sm_congr
  intro e he
  have key : ∀ x ∈ S.cells, one (q x) = sm (fun p => one (x = p)) (S.cells.filter q) := by
    intro x hx
    by_cases k : q x
    · rw [one_pos k, sm_one (nodup_filter _ S.nc) (List.mem_filter.2 ⟨hx, by simpa using k⟩)
        fun y _ hy => one_neg fun e => hy e.symm, one_pos rfl]
    · rw [one_neg k, sm_none]
      intro y hy
      apply one_neg
      intro e
      rw [e] at k
      exact k (by simpa using (List.mem_filter.1 hy).2)
  have mul : ∀ (c : Nat) (f : C → Nat) (l : List C), sm f l * c = sm (fun p => f p * c) l := by
    intro c f l
    induction l with
    | nil => simp only [sm, Nat.zero_mul]
    | cons x l ih => simp only [sm, Nat.add_mul, ih]
  rw [key _ (S.ha e he), key _ (S.hb e he), ← sm_add, mul]

/-- The up edges do not separate any set of faces from the rest. -/
theorem door_on_boundary (T : Forest S) (D : Doors T) (g : F → Bool)
    (up : ∀ e ∈ S.edges, g (S.l e) ≠ g (S.r e) →
      e ∈ D.list ∨ ∃ p ∈ S.cells, T.home p ≠ p ∧ e = T.up p)
    (some : ∃ e ∈ S.edges, g (S.l e) ≠ g (S.r e)) :
    ∃ e ∈ D.list, g (S.l e) ≠ g (S.r e) := by
  apply Classical.byContradiction
  intro no
  have only : ∀ e ∈ S.edges, g (S.l e) ≠ g (S.r e) → ∃ p ∈ S.cells, T.home p ≠ p ∧ e = T.up p := by
    intro e he d
    rcases up e he d with h | h
    · exact absurd ⟨e, h, d⟩ no
    · exact h
  -- no such edge starts at a cell of any rank, by going up from cells of large rank
  have large : ∃ N, ∀ p ∈ S.cells, T.rank p < N := by
    have : ∀ l : List C, ∃ N, ∀ p ∈ l, T.rank p < N := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => absurd h (List.not_mem_nil _)⟩
      | cons x l ih =>
        obtain ⟨N, h⟩ := ih
        refine ⟨N + T.rank x + 1, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with e | hp
        · rw [e]; omega
        · have := h p hp; omega
    exact this _
  obtain ⟨N, hN⟩ := large
  have down : ∀ n, ∀ p ∈ S.cells, T.home p ≠ p → N ≤ T.rank p + n →
      g (S.l (T.up p)) = g (S.r (T.up p)) := by
    intro n
    induction n with
    | zero => intro p hp _ h; have := hN p hp; omega
    | succ n ih =>
      intro p hp hh h
      apply Classical.byContradiction
      intro d
      have ev := S.even g p
      rw [sm_one (x := T.up p) S.ne (T.mem p hp hh)] at ev
      · rw [one_pos d] at ev
        rcases T.ends p hp hh with ⟨e, k, _⟩ | ⟨e, k, _⟩
        · rw [one_pos e, one_neg fun e' => by rw [e'] at k; exact Nat.lt_irrefl _ k] at ev
          exact absurd ev (by decide)
        · rw [one_pos e, one_neg fun e' => by rw [e'] at k; exact Nat.lt_irrefl _ k] at ev
          exact absurd ev (by decide)
      · intro e he ne
        by_cases d' : g (S.l e) ≠ g (S.r e)
        · obtain ⟨q, hq, hq', e'⟩ := only e he d'
          have qp : q ≠ p := fun k => ne (by rw [e', k])
          have small : ¬ N ≤ T.rank q + n := fun k => d' (by rw [e']; exact ih q hq hq' k)
          have : S.a e ≠ p ∧ S.b e ≠ p := by
            rw [e']
            rcases T.ends q hq hq' with ⟨x, k, _⟩ | ⟨x, k, _⟩
            · exact ⟨fun z => qp (x ▸ z), fun z => by rw [z] at k; omega⟩
            · exact ⟨fun z => by rw [z] at k; omega, fun z => qp (x ▸ z)⟩
          rw [one_neg this.1, one_neg this.2, Nat.zero_mul]
        · rw [one_neg d', Nat.mul_zero]
  obtain ⟨e, he, d⟩ := some
  obtain ⟨p, hp, hh, e'⟩ := only e he d
  exact d (by rw [e']; exact down N p hp hh (Nat.le_add_left _ _))

/-- If the boundary of a set of faces consists of up edges and doors, and contains a door, then at
    every region it contains a second door. -/
theorem second_door (T : Forest S) (D : Doors T) (g : F → Bool)
    (up : ∀ e ∈ S.edges, g (S.l e) ≠ g (S.r e) →
      e ∈ D.list ∨ ∃ p ∈ S.cells, T.home p ≠ p ∧ e = T.up p)
    {e : E} (he : e ∈ D.list) (d : g (S.l e) ≠ g (S.r e)) {h : C}
    (eh : T.home (S.a e) = h ∨ T.home (S.b e) = h) :
    ∃ f ∈ D.list, f ≠ e ∧ g (S.l f) ≠ g (S.r f) ∧ (T.home (S.a f) = h ∨ T.home (S.b f) = h) := by
  apply Classical.byContradiction
  intro no
  have ev := even_region (S := S) g fun p => T.home p = h
  have split : sm (fun x => (one (T.home (S.a x) = h) + one (T.home (S.b x) = h)) *
      one (g (S.l x) ≠ g (S.r x))) S.edges % 2 = sm (fun x => one (x = e)) S.edges % 2 := by
    have : ∀ l : List E, (∀ x ∈ l, x ∈ S.edges) →
        sm (fun x => (one (T.home (S.a x) = h) + one (T.home (S.b x) = h)) *
          one (g (S.l x) ≠ g (S.r x))) l % 2 = sm (fun x => one (x = e)) l % 2 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        have ih := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        have hx := hl x (List.mem_cons_self _ _)
        have : (one (T.home (S.a x) = h) + one (T.home (S.b x) = h)) *
            one (g (S.l x) ≠ g (S.r x)) % 2 = one (x = e) % 2 := by
          by_cases k : x = e
          · rw [k, one_pos d, one_pos rfl]
            have := D.cross e he
            rcases eh with z | z
            · rw [one_pos z, one_neg fun z' => this (z.trans z'.symm)]
            · rw [one_pos z, one_neg fun z' => this (z'.trans z.symm)]
          · rw [one_neg k]
            by_cases dx : g (S.l x) ≠ g (S.r x)
            · rcases up x hx dx with m | ⟨p, hp, hh, m⟩
              · have : ¬ (T.home (S.a x) = h ∨ T.home (S.b x) = h) := fun z => no ⟨x, m, k, dx, z⟩
                rw [one_neg fun z => this (Or.inl z), one_neg fun z => this (Or.inr z), Nat.zero_mul]
              · have same : T.home (S.a x) = T.home (S.b x) := by
                  rw [m]
                  rcases T.ends p hp hh with ⟨u, _, v⟩ | ⟨u, _, v⟩
                  · rw [u, v]
                  · rw [u, v]
                rw [same, one_pos dx]; omega
            · rw [one_neg dx, Nat.mul_zero]
        simp only [sm]; omega
    exact this _ fun _ h => h
  rw [split, sm_one S.ne (D.mem e he) fun y _ k => one_neg k, one_pos rfl] at ev
  exact absurd ev (by decide)

/-- The boundary of a set of faces that is neither empty nor everything contains three doors. -/
theorem three_doors (T : Forest S) (D : Doors T) (g : F → Bool)
    (up : ∀ e ∈ S.edges, g (S.l e) ≠ g (S.r e) →
      e ∈ D.list ∨ ∃ p ∈ S.cells, T.home p ≠ p ∧ e = T.up p)
    (some : ∃ e ∈ S.edges, g (S.l e) ≠ g (S.r e)) :
    3 ≤ sm (fun e => one (g (S.l e) ≠ g (S.r e))) D.list := by
  obtain ⟨e, he, d⟩ := door_on_boundary T D g up some
  obtain ⟨f, hf, fe, df, hfe⟩ := second_door T D g up he d (Or.inr rfl)
  have cf := D.cross f hf
  have once := D.once f hf e he
  have third : ∃ k ∈ D.list, k ≠ f ∧ k ≠ e ∧ g (S.l k) ≠ g (S.r k) := by
    rcases hfe with z | z
    · obtain ⟨k, hk, kf, dk, w⟩ := second_door T D g up hf df (h := T.home (S.b f)) (Or.inr rfl)
      refine ⟨k, hk, kf, ?_, dk⟩
      intro ke
      rw [ke] at w
      rcases w with w | w
      · exact fe (once (Or.inr ⟨z, w.symm⟩))
      · exact cf (z.trans w)
    · obtain ⟨k, hk, kf, dk, w⟩ := second_door T D g up hf df (h := T.home (S.a f)) (Or.inl rfl)
      refine ⟨k, hk, kf, ?_, dk⟩
      intro ke
      rw [ke] at w
      rcases w with w | w
      · exact fe (once (Or.inl ⟨w.symm, z⟩))
      · exact cf (w.symm.trans z.symm)
  obtain ⟨k, hk, kf, ke, dk⟩ := third
  have : [e, f, k].length ≤ (D.list.filter fun e => g (S.l e) ≠ g (S.r e)).length := by
    apply length_le
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨fun h => fe h.symm, fun h => ke h.symm⟩, fun h => kf h.symm, not_false, List.Pairwise.nil⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h <;> rw [h] <;> refine List.mem_filter.2 ⟨?_, ?_⟩ <;>
        first | assumption | simpa using d | simpa using df | simpa using dk
  rw [length_filter] at this
  exact this

/-- **Few touching pairs.** Let `x` be the number of cells and faces minus the number of edges. Let
    `t` pairs of regions touch and let there be `v` regions. Then `t + 3 x ≤ 3 v`, except in small
    cases with `t + x ≤ v + 1`. -/
theorem few_doors (T : Forest S) (D : Doors T) (x : Nat)
    (euler : S.cells.length + S.faces.length = S.edges.length + x) :
    D.list.length + x ≤ T.roots.length + 1 ∨ D.list.length + 3 * x ≤ 3 * T.roots.length := by
  -- the edges that are used
  let low := S.cells.filter fun p => T.home p ≠ p
  let X := low.map T.up ++ D.list
  have memlow : ∀ {p}, p ∈ low ↔ p ∈ S.cells ∧ T.home p ≠ p := by
    intro p
    simp only [low, List.mem_filter, decide_eq_true_eq]
  have inj : ∀ p ∈ low, ∀ q ∈ low, T.up p = T.up q → p = q := by
    intro p hp q hq e
    have ⟨p1, p2⟩ := memlow.1 hp
    have ⟨q1, q2⟩ := memlow.1 hq
    have hp := T.ends p p1 p2
    have hq := T.ends q q1 q2
    rw [e] at hp
    rcases hp with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases hq with ⟨c, d, _⟩ | ⟨c, d, _⟩
    · exact a.symm.trans c
    · rw [c] at b; rw [a] at d; omega
    · rw [c] at b; rw [a] at d; omega
    · exact a.symm.trans c
  have nX : X.Nodup := by
    have n1 : (low.map T.up).Nodup := by
      have : ∀ l : List C, l.Nodup → (∀ p ∈ l, p ∈ low) → (l.map T.up).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons y l ih =>
          intro nd h
          have ⟨a, b⟩ := List.nodup_cons.1 nd
          rw [List.map_cons]
          refine List.nodup_cons.2 ⟨fun k => ?_, ih b fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
          obtain ⟨z, hz, e⟩ := List.mem_map.1 k
          have := inj z (h z (List.mem_cons_of_mem _ hz)) y (h y (List.mem_cons_self _ _)) e
          rw [this] at hz
          exact a hz
      exact this low (nodup_filter _ S.nc) fun _ h => h
    refine List.pairwise_append.2 ⟨n1, D.nd, ?_⟩
    intro e he f hf k
    obtain ⟨p, hp, e'⟩ := List.mem_map.1 he
    have ⟨p1, p2⟩ := memlow.1 hp
    rw [← k, ← e'] at hf
    have := D.cross _ hf
    rcases T.ends p p1 p2 with ⟨u, _, v⟩ | ⟨u, _, v⟩
    · rw [u, v] at this; exact this rfl
    · rw [u, v] at this; exact this rfl
  have sX : ∀ e ∈ X, e ∈ S.edges := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨p, hp, e'⟩ := List.mem_map.1 h
      have ⟨p1, p2⟩ := memlow.1 hp
      rw [← e']; exact T.mem p p1 p2
    · exact D.mem e h
  have cX : X.length + T.roots.length = S.cells.length + D.list.length := by
    have : low.length + T.roots.length = S.cells.length := by
      simp only [low, Forest.roots]
      rw [length_filter, length_filter, ← sm_add, sm_congr (g := fun _ => 1), sm_const, Nat.one_mul]
      intro p _
      by_cases k : T.home p = p
      · rw [one_pos k, one_neg (not_not_intro k)]
      · rw [one_neg k, one_pos k]
    simp only [X, List.length_append, List.length_map]; omega
  -- the other edges join faces
  have out := length_out nX sX
  let L := S.edges.filter fun e => e ∉ X
  obtain ⟨cls, R, nR, _, h2, h3, h4⟩ := pieces S.faces S.nf (L.map fun e => (S.l e, S.r e)) (by
    intro q hq
    obtain ⟨e, he, e'⟩ := List.mem_map.1 hq
    rw [← e']
    have := (List.mem_filter.1 he).1
    exact ⟨S.hl e this, S.hr e this⟩)
  rw [List.length_map] at h4
  have same : ∀ e ∈ S.edges, e ∉ X → cls (S.l e) = cls (S.r e) := by
    intro e he k
    exact h3 (S.l e, S.r e) (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using k⟩, rfl⟩)
  by_cases two : R.length ≤ 1
  · left; simp only [L] at h4; omega
  right
  -- every piece has three doors on its boundary
  have each : ∀ q ∈ R, 3 ≤ sm (fun e => one (decide (cls (S.l e) = q) ≠ decide (cls (S.r e) = q))) D.list := by
    intro q hq
    apply three_doors T D (fun f => decide (cls f = q))
    · intro e he d
      by_cases k : e ∈ X
      · rcases List.mem_append.1 k with h | h
        · obtain ⟨p, hp, e'⟩ := List.mem_map.1 h
          have ⟨p1, p2⟩ := memlow.1 hp
          exact Or.inr ⟨p, p1, p2, e'.symm⟩
        · exact Or.inl h
      · exact absurd (by rw [same e he k]) d
    · apply Classical.byContradiction
      intro no
      have all : ∀ e ∈ S.edges, decide (cls (S.l e) = q) = decide (cls (S.r e) = q) := by
        intro e he
        apply Classical.byContradiction
        intro k
        exact no ⟨e, he, k⟩
      have : ∀ r ∈ R, r = q := by
        intro r hr
        have := S.joined (fun f => decide (cls f = q)) all q (h2 q hq).1 r (h2 r hr).1
        dsimp only at this
        rw [(h2 q hq).2, (h2 r hr).2] at this
        simpa using this.symm
      have := length_le (m := [q]) nR fun r hr => by rw [this r hr]; exact List.mem_cons_self _ _
      simp only [List.length_cons, List.length_nil] at this
      omega
  have total := sm_le each
  rw [sm_const, sm_swap] at total
  have atmost : sm (fun e => sm (fun q => one (decide (cls (S.l e) = q) ≠ decide (cls (S.r e) = q))) R) D.list
      ≤ sm (fun _ => 2) D.list := by
    apply sm_le
    intro e _
    have h : sm (fun q => one (decide (cls (S.l e) = q) ≠ decide (cls (S.r e) = q))) R ≤
        sm (fun q => one (cls (S.l e) = q) + one (cls (S.r e) = q)) R := by
      apply sm_le
      intro q _
      by_cases k : cls (S.l e) = q <;> by_cases k' : cls (S.r e) = q <;>
        simp [one, k, k']
    rw [sm_add] at h
    have h1 := sm_eq_le (cls (S.l e)) nR
    have h2 := sm_eq_le (cls (S.r e)) nR
    omega
  rw [sm_const] at atmost
  simp only [L] at h4
  omega

end Count

/-! ## Named regions on a surface -/

section Named
variable {C E F N : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F]

/-- Two cells with a common edge. -/
def Link (S : Surface C E F) (p q : C) : Prop :=
  ∃ e ∈ S.edges, (S.a e = p ∧ S.b e = q) ∨ (S.a e = q ∧ S.b e = p)

/-- A walk from cell to cell. -/
inductive Walk (S : Surface C E F) : C → C → Prop
  | stop (p) : Walk S p p
  | step {p q r} : Link S p q → Walk S q r → Walk S p r

/-- A walk through legal cells with one name. -/
inductive Same (S : Surface C E F) (P : C → Prop) (nm : C → N) : C → C → Prop
  | stop {p} : P p → Same S P nm p p
  | step {p q r} : P p → Link S p q → nm p = nm q → Same S P nm q r → Same S P nm p r

variable {S : Surface C E F} {P : C → Prop} {nm : C → N}

theorem Link.symm {p q : C} : Link S p q → Link S q p
  | ⟨e, he, h⟩ => ⟨e, he, h.symm⟩

theorem Link.mem {p q : C} : Link S p q → p ∈ S.cells ∧ q ∈ S.cells
  | ⟨e, he, h⟩ => by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a, ← b]; exact ⟨S.ha e he, S.hb e he⟩
    · rw [← a, ← b]; exact ⟨S.hb e he, S.ha e he⟩

theorem Same.first {p q : C} (h : Same S P nm p q) : P p := by cases h <;> assumption

theorem Same.last {p q : C} (h : Same S P nm p q) : P q := by
  induction h with
  | stop h => exact h
  | step _ _ _ _ ih => exact ih

theorem Same.name {p q : C} (h : Same S P nm p q) : nm p = nm q := by
  induction h with
  | stop _ => rfl
  | step _ _ e _ ih => exact e.trans ih

theorem Same.trans {p q r : C} (h : Same S P nm p q) (k : Same S P nm q r) : Same S P nm p r := by
  induction h with
  | stop _ => exact k
  | step a b c _ ih => exact .step a b c (ih k)

theorem Same.symm {p q : C} (h : Same S P nm p q) : Same S P nm q p := by
  induction h with
  | stop h => exact .stop h
  | step a b c t ih => exact ih.trans (.step t.first b.symm c.symm (.stop a))

/-- A true statement about some number is true about a least one. -/
theorem least {Q : Nat → Prop} (h : ∃ n, Q n) : ∃ n, Q n ∧ ∀ m, m < n → ¬ Q m := by
  apply Classical.byContradiction
  intro no
  have : ∀ n, ∀ m, m < n → ¬ Q m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm q
      have : m = n ∨ m < n := by omega
      rcases this with e | k
      · rw [e] at q; exact no ⟨n, q, ih⟩
      · exact ih m k q
  obtain ⟨n, hn⟩ := h
  exact this (n + 1) n (Nat.lt_succ_self n) hn

/-- The number of steps to the nearest marked cell, where a step from a blocked cell may go anywhere and a
    step from a legal cell keeps the name. -/
inductive To (S : Surface C E F) (P : C → Prop) (nm : C → N) (root : C → Prop) : Nat → C → Prop
  | zero {p} : root p → To S P nm root 0 p
  | succ {n p q} : Link S p q → (P p → P q ∧ nm p = nm q) → To S P nm root n q →
      To S P nm root (n + 1) p

/-- Follow `f` for `n` steps. -/
def iter (f : C → C) : Nat → C → C
  | 0, p => p
  | n + 1, p => iter f n (f p)

/-- **The regions form a forest.** Every cell gets a home. The home of a legal cell lies in its own
    region, and cells of one region have one home. Blocked cells join some region. -/
theorem forest (joined : ∀ p ∈ S.cells, ∀ q ∈ S.cells, Walk S p q) {p0 : C} (h0 : p0 ∈ S.cells)
    (l0 : P p0) (e0 : E) : ∃ T : Forest S, (∀ p ∈ S.cells, P p → Same S P nm p (T.home p)) ∧
      (∀ p ∈ S.cells, P (T.home p)) ∧ (∀ p ∈ S.cells, ∀ q, Same S P nm p q → T.home p = T.home q) := by
  have dec : ∀ p q, Decidable (Same S P nm p q) := fun _ _ => Classical.propDecidable _
  -- one cell for each region
  let rt : C → C := fun p => (S.cells.find? fun q => decide (Same S P nm q p)).getD p
  have rt_some : ∀ p ∈ S.cells, P p → ∃ q, (S.cells.find? fun q => decide (Same S P nm q p)) = some q := by
    intro p hp l
    apply Classical.byContradiction
    intro no
    have : (S.cells.find? fun q => decide (Same S P nm q p)) = none := by
      cases h : S.cells.find? fun q => decide (Same S P nm q p) with
      | none => rfl
      | some q => exact absurd ⟨q, h⟩ no
    have := List.find?_eq_none.1 this p hp
    exact this (by simpa using Same.stop l)
  have rt_same : ∀ p ∈ S.cells, P p → rt p ∈ S.cells ∧ Same S P nm (rt p) p := by
    intro p hp l
    obtain ⟨q, hq⟩ := rt_some p hp l
    have : rt p = q := by simp only [rt, hq, Option.getD_some]
    rw [this]
    exact ⟨List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
  have rt_eq : ∀ p ∈ S.cells, ∀ q, Same S P nm p q → rt p = rt q := by
    intro p hp q h
    obtain ⟨r, hr⟩ := rt_some p hp h.first
    have : (fun x => decide (Same S P nm x p)) = fun x => decide (Same S P nm x q) := by
      funext x
      exact decide_eq_decide.2 ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
    have hr' := hr
    rw [this] at hr'
    simp only [rt, hr, hr', Option.getD_some]
  let root : C → Prop := fun p => p ∈ S.cells ∧ P p ∧ rt p = p
  -- every cell reaches one of them
  have legal_to : ∀ p ∈ S.cells, P p → ∃ n, To S P nm root n p := by
    intro p hp l
    have ⟨a, b⟩ := rt_same p hp l
    have r : root (rt p) := ⟨a, b.first, rt_eq _ a _ b⟩
    have : ∀ {u v}, Same S P nm u v → root v → ∃ n, To S P nm root n u := by
      intro u v h
      induction h with
      | stop _ => intro r; exact ⟨0, .zero r⟩
      | step _ b c t ih =>
        intro r
        obtain ⟨n, hn⟩ := ih r
        exact ⟨n + 1, .succ b (fun _ => ⟨t.first, c⟩) hn⟩
    exact this b.symm r
  have all_to : ∀ p ∈ S.cells, ∃ n, To S P nm root n p := by
    intro p hp
    have : ∀ {u v}, Walk S u v → u ∈ S.cells → (∃ n, To S P nm root n v) →
        ∃ n, To S P nm root n u := by
      intro u v h
      induction h with
      | stop _ => intro _ k; exact k
      | step b _ ih =>
        rename_i x y z _
        intro hu k
        by_cases l : P x
        · exact legal_to x hu l
        · obtain ⟨n, hn⟩ := ih b.mem.2 k
          exact ⟨n + 1, .succ b (fun k => absurd k l) hn⟩
    exact this (joined p hp p0 h0) hp (legal_to p0 h0 l0)
  have hrank : ∃ rank : C → Nat, ∀ p, p ∈ S.cells → To S P nm root (rank p) p ∧
      ∀ m, m < rank p → ¬ To S P nm root m p := by
    apply Classical.axiomOfChoice (r := fun p n => p ∈ S.cells → To S P nm root n p ∧
      ∀ m, m < n → ¬ To S P nm root m p)
    intro p
    by_cases hp : p ∈ S.cells
    · obtain ⟨n, hn⟩ := least (all_to p hp)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hp⟩
  obtain ⟨rank, hrank⟩ := hrank
  have hnext : ∃ next : C → E × C, ∀ p, p ∈ S.cells → rank p ≠ 0 → (next p).1 ∈ S.edges ∧
      ((S.a (next p).1 = p ∧ S.b (next p).1 = (next p).2) ∨
        (S.a (next p).1 = (next p).2 ∧ S.b (next p).1 = p)) ∧
      (P p → P (next p).2 ∧ nm p = nm (next p).2) ∧ rank (next p).2 + 1 = rank p := by
    apply Classical.axiomOfChoice (r := fun p (x : E × C) => p ∈ S.cells → rank p ≠ 0 → x.1 ∈ S.edges ∧
      ((S.a x.1 = p ∧ S.b x.1 = x.2) ∨ (S.a x.1 = x.2 ∧ S.b x.1 = p)) ∧
      (P p → P x.2 ∧ nm p = nm x.2) ∧ rank x.2 + 1 = rank p)
    intro p
    by_cases hp : p ∈ S.cells ∧ rank p ≠ 0
    · have ⟨h1, h2⟩ := hrank p hp.1
      generalize rk : rank p = k at h1 h2
      cases h1 with
      | zero _ => exact absurd rk hp.2
      | @succ n _ q b c d =>
        have hq := b.mem.2
        obtain ⟨e, he, h⟩ := b
        refine ⟨(e, q), fun _ _ => ⟨he, h, c, ?_⟩⟩
        have ⟨k1, k2⟩ := hrank q hq
        have u : ¬ n < rank q := fun k => k2 n k d
        have v : ¬ rank q < n := fun k => h2 (rank q + 1) (by omega) (.succ ⟨e, he, h⟩ c k1)
        show rank q + 1 = n + 1
        omega
    · exact ⟨(e0, p), fun h h' => absurd ⟨h, h'⟩ hp⟩
  obtain ⟨next, hnext⟩ := hnext
  let home : C → C := fun p => iter (fun x => (next x).2) (rank p) p
  have home_zero : ∀ p, rank p = 0 → home p = p := by
    intro p h
    simp only [home, h, iter]
  have home_next : ∀ p ∈ S.cells, rank p ≠ 0 → home p = home (next p).2 := by
    intro p hp h
    have := (hnext p hp h).2.2.2
    simp only [home]
    rw [← this]
    rfl
  have cell_next : ∀ p ∈ S.cells, rank p ≠ 0 → (next p).2 ∈ S.cells := by
    intro p hp h
    have ⟨a, b, _⟩ := hnext p hp h
    rcases b with ⟨_, b⟩ | ⟨b, _⟩
    · rw [← b]; exact S.hb _ a
    · rw [← b]; exact S.ha _ a
  have home_root : ∀ n, ∀ p ∈ S.cells, rank p = n → rank (home p) = 0 ∧ root (home p) ∧
      (P p → Same S P nm p (home p)) := by
    intro n
    induction n with
    | zero =>
      intro p hp h
      rw [home_zero p h]
      have := (hrank p hp).1
      rw [h] at this
      cases this with
      | zero r => exact ⟨h, r, fun l => .stop l⟩
    | succ n ih =>
      intro p hp h
      have h' : rank p ≠ 0 := by omega
      have ⟨a, b, c, d⟩ := hnext p hp h'
      rw [home_next p hp h']
      have ⟨i1, i2, i3⟩ := ih (next p).2 (cell_next p hp h') (by omega)
      exact ⟨i1, i2, fun l => .step l ⟨_, a, by
        rcases b with b | b
        · exact Or.inl b
        · exact Or.inr b⟩ (c l).2 (i3 (c l).1)⟩
  have nz : ∀ p, home p ≠ p → rank p ≠ 0 := fun p h k => h (home_zero p k)
  refine ⟨⟨home, rank, fun p => (next p).1, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    have ⟨a, b, _⟩ := home_root _ p hp rfl
    exact ⟨b.1, home_zero _ a⟩
  · intro p hp h
    exact (hnext p hp (nz p h)).1
  · intro p hp h
    have h' := nz p h
    have ⟨_, b, _, d⟩ := hnext p hp h'
    have e := home_next p hp h'
    rcases b with ⟨u, v⟩ | ⟨u, v⟩
    · exact Or.inl ⟨u, by show rank (S.b (next p).1) < rank p; rw [v]; omega,
        by show home (S.b (next p).1) = home p; rw [v]; exact e.symm⟩
    · exact Or.inr ⟨v, by show rank (S.a (next p).1) < rank p; rw [u]; omega,
        by show home (S.a (next p).1) = home p; rw [u]; exact e.symm⟩
  · intro p hp l
    exact (home_root _ p hp rfl).2.2 l
  · intro p hp
    exact (home_root _ p hp rfl).2.1.2.1
  · intro p hp q h
    have hq : q ∈ S.cells := by
      clear l0 h0
      induction h with
      | stop _ => exact hp
      | step _ b _ _ ih => exact ih b.mem.2
    have ⟨_, a, a'⟩ := home_root _ p hp rfl
    have ⟨_, b, b'⟩ := home_root _ q hq rfl
    have : Same S P nm (home p) (home q) := ((a' h.first).symm.trans h).trans (b' h.last)
    have := rt_eq _ a.1 _ this
    exact a.2.2.symm.trans (this.trans b.2.2)

/-- From a list keep one entry of each kind. -/
theorem one_of_each {α : Type} (K : α → α → Prop) (sym : ∀ {x y}, K x y → K y x)
    (rfl' : ∀ x, K x x) : ∀ l : List α, l.Nodup → ∃ m : List α, m.Nodup ∧ (∀ x ∈ m, x ∈ l) ∧
      (∀ x ∈ m, ∀ y ∈ m, K x y → x = y) ∧ ∀ x ∈ l, ∃ y ∈ m, K y x
  | [], _ => ⟨[], List.Pairwise.nil, fun _ h => h, fun _ h => absurd h (List.not_mem_nil _),
      fun _ h => absurd h (List.not_mem_nil _)⟩
  | z :: l, nd => by
    have ⟨nz, nl⟩ := List.nodup_cons.1 nd
    obtain ⟨m, n, s, o, t⟩ := one_of_each K sym rfl' l nl
    by_cases h : ∃ y ∈ m, K y z
    · refine ⟨m, n, fun x hx => List.mem_cons_of_mem _ (s x hx), o, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with e | hx
      · rw [e]; exact h
      · exact t x hx
    · refine ⟨z :: m, List.nodup_cons.2 ⟨fun k => nz (s z k), n⟩, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with e | hx
        · rw [e]; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (s x hx)
      · intro x hx y hy k
        rcases List.mem_cons.1 hx with e | hx <;> rcases List.mem_cons.1 hy with e' | hy
        · rw [e, e']
        · rw [e] at k; exact absurd ⟨y, hy, sym k⟩ h
        · rw [e'] at k; exact absurd ⟨x, hx, k⟩ h
        · exact o x hx y hy k
      · intro x hx
        rcases List.mem_cons.1 hx with e | hx
        · rw [e]; exact ⟨z, List.mem_cons_self _ _, rfl' z⟩
        · obtain ⟨y, hy, k⟩ := t x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, k⟩

/-- **Many next names force many touching pairs.** Suppose that from every legal cell one can go
    directly to `d` other names. Then there are numbers `t` of touching pairs and `v` of regions with
    `d v ≤ 2 t`, and `few_doors` bounds `t` from above. -/
theorem region_bound (x d : Nat) (euler : S.cells.length + S.faces.length = S.edges.length + x)
    (joined : ∀ p ∈ S.cells, ∀ q ∈ S.cells, Walk S p q) {p0 : C} (h0 : p0 ∈ S.cells) (l0 : P p0)
    (e0 : E)
    (many : ∀ p ∈ S.cells, P p → ∃ ws : List N, ws.Nodup ∧ ws.length = d ∧
      ∀ w ∈ ws, w ≠ nm p ∧ ∃ q r, Same S P nm p q ∧ Link S q r ∧ P r ∧ nm r = w) :
    ∃ t v, 0 < v ∧ d * v ≤ 2 * t ∧ (t + x ≤ v + 1 ∨ t + 3 * x ≤ 3 * v) := by
  obtain ⟨T, hT1, hT2, hT3⟩ := forest (nm := nm) joined h0 l0 e0
  let K : E → E → Prop := fun e f =>
    (T.home (S.a e) = T.home (S.a f) ∧ T.home (S.b e) = T.home (S.b f)) ∨
    (T.home (S.a e) = T.home (S.b f) ∧ T.home (S.b e) = T.home (S.a f))
  have Ksym : ∀ {e f}, K e f → K f e := by
    intro e f h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b.symm, a.symm⟩
  obtain ⟨D, n, s, o, t⟩ := one_of_each K Ksym (fun _ => Or.inl ⟨rfl, rfl⟩)
    (S.edges.filter fun e => T.home (S.a e) ≠ T.home (S.b e)) (nodup_filter _ S.ne)
  have hD : ∀ e ∈ D, e ∈ S.edges ∧ T.home (S.a e) ≠ T.home (S.b e) := by
    intro e he
    have := List.mem_filter.1 (s e he)
    exact ⟨this.1, by simpa using this.2⟩
  let doors : Doors T := ⟨D, n, fun e he => (hD e he).1, fun e he => (hD e he).2, o⟩
  have pos : 0 < T.roots.length := by
    have ⟨a, b⟩ := T.root p0 h0
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨a, by simpa using b⟩)
  refine ⟨D.length, T.roots.length, pos, ?_,
    few_doors T doors x euler⟩
  have each : ∀ h ∈ T.roots, d ≤
      sm (fun e => one (T.home (S.a e) = h) + one (T.home (S.b e) = h)) D := by
    intro h hh
    have ⟨h1, h2⟩ := List.mem_filter.1 hh
    have h2 : T.home h = h := by simpa using h2
    have lh : P h := by have := hT2 h h1; rwa [h2] at this
    obtain ⟨ws, nw, lw, hw⟩ := many h h1 lh
    have := length_le_of_partner (l := ws)
      (m := D.filter fun e => T.home (S.a e) = h ∨ T.home (S.b e) = h)
      (fun e w => (T.home (S.a e) = h ∧ nm (T.home (S.b e)) = w) ∨
        (T.home (S.b e) = h ∧ nm (T.home (S.a e)) = w)) nw ?_ ?_
    · rw [lw, length_filter] at this
      refine Nat.le_trans this (sm_le fun e _ => ?_)
      unfold one
      split
      · rename_i k
        rcases k with k | k
        · rw [if_pos k]; omega
        · rw [if_pos k]; omega
      · omega
    · intro w hw'
      obtain ⟨ne, q, r, sq, lk, lr, e⟩ := hw w hw'
      have hr := lk.mem.2
      have homeq : T.home q = h := by rw [← hT3 h h1 q sq, h2]
      have namer : nm (T.home r) = w := by rw [← (hT1 r hr lr).name, e]
      have ne' : T.home r ≠ h := by
        intro k
        rw [k] at namer
        exact ne namer.symm
      obtain ⟨f, hf, ends⟩ := lk
      have hf' : f ∈ S.edges.filter fun e => T.home (S.a e) ≠ T.home (S.b e) := by
        refine List.mem_filter.2 ⟨hf, ?_⟩
        rcases ends with ⟨u, v⟩ | ⟨u, v⟩
        · rw [u, v, homeq]; simpa using fun k => ne' k.symm
        · rw [u, v, homeq]; simpa using ne'
      obtain ⟨g, hg, k⟩ := t f hf'
      have : (T.home (S.a g) = h ∧ T.home (S.b g) = T.home r) ∨
          (T.home (S.b g) = h ∧ T.home (S.a g) = T.home r) := by
        rcases ends with ⟨u, v⟩ | ⟨u, v⟩ <;> simp only [K, u, v, homeq] at k
        · rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact Or.inl ⟨k1, k2⟩
          · exact Or.inr ⟨k2, k1⟩
        · rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact Or.inr ⟨k2, k1⟩
          · exact Or.inl ⟨k1, k2⟩
      refine ⟨g, List.mem_filter.2 ⟨hg, ?_⟩, ?_⟩
      · rcases this with k | k
        · simpa using Or.inl k.1
        · simpa using Or.inr k.1
      · rcases this with k | k
        · exact Or.inl ⟨k.1, by rw [k.2]; exact namer⟩
        · exact Or.inr ⟨k.1, by rw [k.2]; exact namer⟩
    · intro e w w' he a b
      have cr := (hD e (List.mem_filter.1 he).1).2
      rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact a2.symm.trans b2
      · exact absurd (a1.trans b1.symm) cr
      · exact absurd (b1.trans a1.symm) cr
      · exact a2.symm.trans b2
  have total := sm_le each
  rw [sm_const, sm_swap] at total
  have atmost : sm (fun e => sm (fun h => one (T.home (S.a e) = h) + one (T.home (S.b e) = h)) T.roots) D
      ≤ sm (fun _ => 2) D := by
    apply sm_le
    intro e _
    have nr : T.roots.Nodup := nodup_filter _ S.nc
    have h1 := sm_eq_le (T.home (S.a e)) nr
    have h2 := sm_eq_le (T.home (S.b e)) nr
    rw [sm_add]
    omega
  rw [sm_const] at atmost
  omega

end Named

/-! ## The torus and the ring as surfaces -/

section Grids
variable {α β : Type}

/-- All pairs of entries of two lists. -/
def prod (l : List α) (m : List β) : List (α × β) := l.bind fun x => m.map fun y => (x, y)

theorem mem_prod {l : List α} {m : List β} {z : α × β} : z ∈ prod l m ↔ z.1 ∈ l ∧ z.2 ∈ m := by
  obtain ⟨x, y⟩ := z
  simp only [prod, List.mem_bind, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, e, e'⟩
    rw [← e, ← e']; exact ⟨ha, hb⟩
  · rintro ⟨h, k⟩
    exact ⟨x, h, y, k, rfl, rfl⟩

theorem sm_append (f : α → Nat) : ∀ l m : List α, sm f (l ++ m) = sm f l + sm f m
  | [], m => by simp only [List.nil_append, sm, Nat.zero_add]
  | x :: l, m => by
    show f x + sm f (l ++ m) = f x + sm f l + sm f m
    rw [sm_append f l m, Nat.add_assoc]

theorem sm_map (f : β → Nat) (g : α → β) : ∀ l : List α, sm f (l.map g) = sm (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sm, sm_map f g l]

theorem sm_prod (f : α × β → Nat) (m : List β) : ∀ l : List α,
    sm f (prod l m) = sm (fun x => sm (fun y => f (x, y)) m) l
  | [] => rfl
  | x :: l => by
    have := sm_prod f m l
    simp only [prod, List.bind_cons, sm_append, sm_map, sm] at this ⊢
    rw [this]

theorem length_prod (l : List α) (m : List β) : (prod l m).length = m.length * l.length := by
  have h := sm_const 1 (prod l m)
  rw [Nat.one_mul, sm_prod] at h
  rw [← h, sm_congr (g := fun _ => m.length), sm_const]
  intro x _
  rw [sm_const, Nat.one_mul]

theorem nodup_prod {m : List β} (nm : m.Nodup) : ∀ {l : List α}, l.Nodup → (prod l m).Nodup
  | [], _ => List.Pairwise.nil
  | x :: l, nd => by
    have ⟨nx, nl⟩ := List.nodup_cons.1 nd
    have ih := nodup_prod nm nl
    have e : prod (x :: l) m = m.map (fun y => (x, y)) ++ prod l m := by
      simp only [prod, List.bind_cons]
    rw [e]
    refine List.pairwise_append.2 ⟨?_, ih, ?_⟩
    · clear e ih
      induction m with
      | nil => exact List.Pairwise.nil
      | cons y m ihm =>
        have ⟨ny, nm'⟩ := List.nodup_cons.1 nm
        rw [List.map_cons]
        refine List.nodup_cons.2 ⟨fun h => ?_, ihm nm'⟩
        obtain ⟨z, hz, k⟩ := List.mem_map.1 h
        rw [(Prod.mk.inj k).2] at hz
        exact ny hz
    · intro z hz w hw k
      obtain ⟨y, _, e⟩ := List.mem_map.1 hz
      have := (mem_prod.1 hw).1
      rw [← k, ← e] at this
      exact nx this

/-- The next click of a dial with `n` clicks. -/
def fwd (n i : Nat) : Nat := if i + 1 = n then 0 else i + 1

/-- The click before. -/
def bwd (n i : Nat) : Nat := if i = 0 then n - 1 else i - 1

theorem fwd_lt {n i : Nat} (h : i < n) : fwd n i < n := by unfold fwd; split <;> omega
theorem bwd_lt {n i : Nat} (h : i < n) : bwd n i < n := by unfold bwd; split <;> omega
theorem fwd_eq {n i j : Nat} (h : i < n) (k : j < n) : fwd n i = j ↔ i = bwd n j := by
  unfold fwd bwd; split <;> split <;> omega

/-- The faces around a cell of the torus. Each square is cut into two triangles along the diagonal from
    its first corner. `false` is the triangle below the diagonal. -/
abbrev Face := (Nat × Nat) × Bool

/-- An edge starts at a cell. Kind 0 goes one click of the first dial, kind 1 one click of the second
    dial, kind 2 both. Kind 2 is only an aid. A machine without such moves is covered all the more. -/
abbrev Edge := (Nat × Nat) × Nat

def far (A B : Nat) (e : Edge) : Nat × Nat :=
  if e.2 = 0 then (fwd A e.1.1, e.1.2) else if e.2 = 1 then (e.1.1, fwd B e.1.2)
  else (fwd A e.1.1, fwd B e.1.2)

def left (e : Edge) : Face := if e.2 = 1 then (e.1, true) else (e.1, false)

def right (A B : Nat) (e : Edge) : Face :=
  if e.2 = 0 then ((e.1.1, bwd B e.1.2), true) else if e.2 = 1 then ((bwd A e.1.1, e.1.2), false)
  else (e.1, true)

def places (A B : Nat) : List (Nat × Nat) := prod (List.range A) (List.range B)

theorem mem_places {A B : Nat} {p : Nat × Nat} : p ∈ places A B ↔ p.1 < A ∧ p.2 < B := by
  simp only [places, mem_prod, List.mem_range]

/-- Walking once around a cell through its six faces a set of faces is entered as often as left. -/
theorem six_even : ∀ a b c d e f : Bool, (one (a ≠ f) + one (b ≠ c) + one (a ≠ b) + (one (c ≠ d) +
    (one (f ≠ e) + one (e ≠ d)))) % 2 = 0 := by decide

theorem far_mem {A B : Nat} {e : Edge} (h : e.1 ∈ places A B) : far A B e ∈ places A B := by
  have ⟨h, k⟩ := mem_places.1 h
  have h' := fwd_lt h
  have k' := fwd_lt k
  apply mem_places.2
  unfold far
  split
  · exact ⟨h', k⟩
  · split
    · exact ⟨h, k'⟩
    · exact ⟨h', k'⟩

/-- All faces are joined, even if no step is allowed across the edges of kind 0 in row 0. -/
theorem faces_joined {A B : Nat} (g : Face → Bool)
    (h0 : ∀ x y, x < A → y + 1 < B → g ((x, y + 1), false) = g ((x, y), true))
    (h1 : ∀ x y, x < A → y < B → g ((x, y), true) = g ((bwd A x, y), false))
    (h2 : ∀ x y, x < A → y < B → g ((x, y), false) = g ((x, y), true)) :
    ∀ f ∈ prod (places A B) [false, true], ∀ f' ∈ prod (places A B) [false, true], g f = g f' := by
  have row : ∀ y x, x < A → y < B → g ((x, y), false) = g ((0, y), false) := by
    intro y x
    induction x with
    | zero => intro _ _; rfl
    | succ x ih =>
      intro hx hy
      rw [h2 _ _ hx hy, h1 _ _ hx hy, show bwd A (x + 1) = x from by simp [bwd], ih (by omega) hy]
  have col : ∀ y, 0 < A → y < B → g ((0, y), false) = g ((0, 0), false) := by
    intro y hA
    induction y with
    | zero => intro _; rfl
    | succ y ih =>
      intro hy
      rw [h0 _ _ hA hy, ← h2 _ _ hA (by omega), ih (by omega)]
  have all : ∀ f ∈ prod (places A B) [false, true], g f = g ((0, 0), false) := by
    intro f hf
    have ⟨a, b⟩ := mem_prod.1 hf
    have ⟨u, v⟩ := mem_places.1 a
    obtain ⟨⟨x, y⟩, t⟩ := f
    have base : g ((x, y), false) = g ((0, 0), false) := by
      rw [row y x u v, col y (Nat.zero_lt_of_lt u) v]
    cases t with
    | false => exact base
    | true => rw [← h2 x y u v]; exact base
  intro f hf f' hf'
  rw [all f hf, all f' hf']

/-- The torus grid with `A` by `B` cells. -/
def torus (A B : Nat) : Surface (Nat × Nat) Edge Face where
  cells := places A B
  edges := prod (places A B) [0, 1, 2]
  faces := prod (places A B) [false, true]
  a := fun e => e.1
  b := far A B
  l := left
  r := right A B
  nc := nodup_prod (List.nodup_range _) (List.nodup_range _)
  ne := nodup_prod (by decide) (nodup_prod (List.nodup_range _) (List.nodup_range _))
  nf := nodup_prod (by decide) (nodup_prod (List.nodup_range _) (List.nodup_range _))
  ha := fun e he => (mem_prod.1 he).1
  hb := by
    intro e he
    have ⟨h, k⟩ := mem_places.1 (mem_prod.1 he).1
    have h' := fwd_lt h
    have k' := fwd_lt k
    apply mem_places.2
    unfold far
    split
    · exact ⟨h', k⟩
    · split
      · exact ⟨h, k'⟩
      · exact ⟨h', k'⟩
  hl := by
    intro e he
    have h := (mem_prod.1 he).1
    unfold left
    split <;> exact mem_prod.2 ⟨h, by simp⟩
  hr := by
    intro e he
    have h := (mem_prod.1 he).1
    have ⟨u, v⟩ := mem_places.1 h
    have u' := bwd_lt u
    have v' := bwd_lt v
    unfold right
    split
    · exact mem_prod.2 ⟨mem_places.2 ⟨u, v'⟩, by simp⟩
    · split
      · exact mem_prod.2 ⟨mem_places.2 ⟨u', v⟩, by simp⟩
      · exact mem_prod.2 ⟨h, by simp⟩
  even := by
    intro g p
    by_cases hp : p ∈ places A B
    · rw [sm_prod]
      have ⟨u, v⟩ := mem_places.1 hp
      have u' := bwd_lt u
      have v' := bwd_lt v
      have nd : (places A B).Nodup := nodup_prod (List.nodup_range _) (List.nodup_range _)
      -- the contribution of each kind of edge
      have from_ : sm (fun q => one (q = p) * (one (g (q, false) ≠ g ((q.1, bwd B q.2), true)) +
          one (g (q, true) ≠ g ((bwd A q.1, q.2), false)) + one (g (q, false) ≠ g (q, true))))
          (places A B) = one (g (p, false) ≠ g ((p.1, bwd B p.2), true)) +
          one (g (p, true) ≠ g ((bwd A p.1, p.2), false)) + one (g (p, false) ≠ g (p, true)) := by
        rw [sm_one nd hp fun y _ k => by rw [one_neg k, Nat.zero_mul], one_pos rfl, Nat.one_mul]
      have to0 : sm (fun q => one ((fwd A q.1, q.2) = p) * one (g (q, false) ≠ g ((q.1, bwd B q.2), true)))
          (places A B) = one (g ((bwd A p.1, p.2), false) ≠ g ((bwd A p.1, bwd B p.2), true)) := by
        rw [sm_one (x := (bwd A p.1, p.2)) nd (mem_places.2 ⟨u', v⟩), one_pos, Nat.one_mul]
        · exact Prod.ext ((fwd_eq u' u).2 rfl) rfl
        · intro q hq k
          rw [one_neg, Nat.zero_mul]
          intro e
          apply k
          have ⟨w, _⟩ := mem_places.1 hq
          rw [← e]
          exact Prod.ext ((fwd_eq w (fwd_lt w)).1 rfl) rfl
      have to1 : sm (fun q => one ((q.1, fwd B q.2) = p) * one (g (q, true) ≠ g ((bwd A q.1, q.2), false)))
          (places A B) = one (g ((p.1, bwd B p.2), true) ≠ g ((bwd A p.1, bwd B p.2), false)) := by
        rw [sm_one (x := (p.1, bwd B p.2)) nd (mem_places.2 ⟨u, v'⟩), one_pos, Nat.one_mul]
        · exact Prod.ext rfl ((fwd_eq v' v).2 rfl)
        · intro q hq k
          rw [one_neg, Nat.zero_mul]
          intro e
          apply k
          have ⟨_, w⟩ := mem_places.1 hq
          rw [← e]
          exact Prod.ext rfl ((fwd_eq w (fwd_lt w)).1 rfl)
      have to2 : sm (fun q => one ((fwd A q.1, fwd B q.2) = p) * one (g (q, false) ≠ g (q, true)))
          (places A B) = one (g ((bwd A p.1, bwd B p.2), false) ≠ g ((bwd A p.1, bwd B p.2), true)) := by
        rw [sm_one (x := (bwd A p.1, bwd B p.2)) nd (mem_places.2 ⟨u', v'⟩), one_pos, Nat.one_mul]
        · exact Prod.ext ((fwd_eq u' u).2 rfl) ((fwd_eq v' v).2 rfl)
        · intro q hq k
          rw [one_neg, Nat.zero_mul]
          intro e
          apply k
          have ⟨w, w'⟩ := mem_places.1 hq
          rw [← e]
          exact Prod.ext ((fwd_eq w (fwd_lt w)).1 rfl) ((fwd_eq w' (fwd_lt w')).1 rfl)
      have sum : sm (fun q => sm (fun k => (one (q = p) + one (far A B (q, k) = p)) *
          one (g (left (q, k)) ≠ g (right A B (q, k)))) [0, 1, 2]) (places A B) =
          sm (fun q => one (q = p) * (one (g (q, false) ≠ g ((q.1, bwd B q.2), true)) +
            one (g (q, true) ≠ g ((bwd A q.1, q.2), false)) + one (g (q, false) ≠ g (q, true))))
            (places A B) +
          (sm (fun q => one ((fwd A q.1, q.2) = p) * one (g (q, false) ≠ g ((q.1, bwd B q.2), true)))
            (places A B) +
          (sm (fun q => one ((q.1, fwd B q.2) = p) * one (g (q, true) ≠ g ((bwd A q.1, q.2), false)))
            (places A B) +
          sm (fun q => one ((fwd A q.1, fwd B q.2) = p) * one (g (q, false) ≠ g (q, true)))
            (places A B))) := by
        rw [← sm_add, ← sm_add, ← sm_add]
        apply sm_congr
        intro q _
        simp only [sm, far, left, right, if_pos, if_neg, Nat.add_mul, Nat.mul_add]
        simp
        omega
      rw [sum, from_, to0, to1, to2]
      exact six_even _ _ _ _ _ _
    · rw [sm_none]
      intro e he
      have h := (mem_prod.1 he).1
      have h1 : e.1 ≠ p := fun k => hp (by rw [← k]; exact h)
      have h2 : far A B e ≠ p := fun k => hp (by rw [← k]; exact far_mem h)
      rw [one_neg h1, one_neg h2, Nat.zero_mul]
  joined := by
    intro g h
    have hh : ∀ p k, p ∈ places A B → k ∈ [0, 1, 2] → g (left (p, k)) = g (right A B (p, k)) :=
      fun p k hp hk => h (p, k) (mem_prod.2 ⟨hp, hk⟩)
    apply faces_joined g
    · intro x y hx hy
      have := hh (x, y + 1) 0 (mem_places.2 ⟨hx, hy⟩) (by simp)
      simpa [left, right, bwd] using this
    · intro x y hx hy
      have := hh (x, y) 1 (mem_places.2 ⟨hx, hy⟩) (by simp)
      simpa [left, right] using this
    · intro x y hx hy
      have := hh (x, y) 2 (mem_places.2 ⟨hx, hy⟩) (by simp)
      simpa [left, right] using this

theorem torus_euler (A B : Nat) :
    (torus A B).cells.length + (torus A B).faces.length = (torus A B).edges.length + 0 := by
  simp only [torus, places, length_prod, List.length_range, List.length_cons, List.length_nil]
  omega

theorem Walk.trans {C E F : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F]
    {S : Surface C E F} {p q r : C} (h : Walk S p q) (k : Walk S q r) : Walk S p r := by
  induction h with
  | stop _ => exact k
  | step a _ ih => exact .step a (ih k)

theorem Walk.symm {C E F : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F]
    {S : Surface C E F} {p q : C} (h : Walk S p q) : Walk S q p := by
  induction h with
  | stop _ => exact .stop _
  | step a _ ih => exact ih.trans (.step a.symm (.stop _))

theorem torus_walk (A B : Nat) : ∀ p ∈ (torus A B).cells, ∀ q ∈ (torus A B).cells,
    Walk (torus A B) p q := by
  have link0 : ∀ x y, x + 1 < A → y < B → Link (torus A B) (x, y) (x + 1, y) := by
    intro x y hx hy
    refine ⟨((x, y), 0), mem_prod.2 ⟨mem_places.2 ⟨by show x < A; omega, hy⟩, by simp⟩, Or.inl ⟨rfl, ?_⟩⟩
    have : x + 1 ≠ A := by omega
    simp [torus, far, fwd, this]
  have link1 : ∀ x y, x < A → y + 1 < B → Link (torus A B) (x, y) (x, y + 1) := by
    intro x y hx hy
    refine ⟨((x, y), 1), mem_prod.2 ⟨mem_places.2 ⟨hx, by show y < B; omega⟩, by simp⟩, Or.inl ⟨rfl, ?_⟩⟩
    have : y + 1 ≠ B := by omega
    simp [torus, far, fwd, this]
  have row : ∀ y x, x < A → y < B → Walk (torus A B) (x, y) (0, y) := by
    intro y x
    induction x with
    | zero => intro _ _; exact .stop _
    | succ x ih => intro hx hy; exact .step (link0 x y hx hy).symm (ih (by omega) hy)
  have col : ∀ y, 0 < A → y < B → Walk (torus A B) (0, y) (0, 0) := by
    intro y hA
    induction y with
    | zero => intro _; exact .stop _
    | succ y ih => intro hy; exact .step (link1 0 y hA hy).symm (ih (by omega))
  have all : ∀ p ∈ (torus A B).cells, Walk (torus A B) p (0, 0) := by
    intro p hp
    have ⟨u, v⟩ := mem_places.1 hp
    obtain ⟨x, y⟩ := p
    exact (row y x u v).trans (col y (Nat.zero_lt_of_lt u) v)
  intro p hp q hq
  exact (all p hp).trans (all q hq).symm

/-- Press some cells of a surface together. `sh` sends each cell to the cell that stands for it, and the
    edges in `drop` have both ends in one pressed cell and are forgotten. -/
def pinch {C E F : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F] (S : Surface C E F)
    (sh : C → C) (drop : E → Bool) (mem : ∀ p ∈ S.cells, sh p ∈ S.cells)
    (twice : ∀ p ∈ S.cells, sh (sh p) = sh p)
    (one_point : ∀ e ∈ S.edges, drop e = true → sh (S.a e) = sh (S.b e))
    (joined : ∀ g : F → Bool, (∀ e ∈ S.edges, drop e = false → g (S.l e) = g (S.r e)) →
      ∀ f ∈ S.faces, ∀ f' ∈ S.faces, g f = g f') : Surface C E F where
  cells := S.cells.filter fun p => sh p = p
  edges := S.edges.filter fun e => drop e = false
  faces := S.faces
  a := fun e => sh (S.a e)
  b := fun e => sh (S.b e)
  l := S.l
  r := S.r
  nc := nodup_filter _ S.nc
  ne := nodup_filter _ S.ne
  nf := S.nf
  ha := fun e he => by
    have h := S.ha e (List.mem_filter.1 he).1
    exact List.mem_filter.2 ⟨mem _ h, by simpa using twice _ h⟩
  hb := fun e he => by
    have h := S.hb e (List.mem_filter.1 he).1
    exact List.mem_filter.2 ⟨mem _ h, by simpa using twice _ h⟩
  hl := fun e he => S.hl e (List.mem_filter.1 he).1
  hr := fun e he => S.hr e (List.mem_filter.1 he).1
  even := by
    intro g p
    have all := even_region (S := S) g fun q => sh q = p
    rw [sm_filter]
    have split : ∀ l : List E, (∀ e ∈ l, e ∈ S.edges) →
        sm (fun e => one (drop e = false) * ((one (sh (S.a e) = p) + one (sh (S.b e) = p)) *
          one (g (S.l e) ≠ g (S.r e)))) l % 2 =
        sm (fun e => (one (sh (S.a e) = p) + one (sh (S.b e) = p)) *
          one (g (S.l e) ≠ g (S.r e))) l % 2 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e l ih =>
        intro h
        have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        have he := h e (List.mem_cons_self _ _)
        have : one (drop e = false) * ((one (sh (S.a e) = p) + one (sh (S.b e) = p)) *
            one (g (S.l e) ≠ g (S.r e))) % 2 = (one (sh (S.a e) = p) + one (sh (S.b e) = p)) *
            one (g (S.l e) ≠ g (S.r e)) % 2 := by
          cases d : drop e with
          | false => rw [one_pos rfl, Nat.one_mul]
          | true =>
            rw [one_neg (by decide), Nat.zero_mul, one_point e he d, ← Nat.two_mul, Nat.mul_assoc,
              Nat.mul_mod_right]
        simp only [sm]; omega
    rw [split _ fun _ h => h]
    exact all
  joined := by
    intro g h
    exact joined g fun e he d => h e (List.mem_filter.2 ⟨he, by simpa using d⟩)

theorem pinch_walk {C E F : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F] {S : Surface C E F}
    {sh : C → C} {drop : E → Bool} {h1 h2 h3 h4} (w : ∀ p ∈ S.cells, ∀ q ∈ S.cells, Walk S p q) :
    ∀ p ∈ (pinch S sh drop h1 h2 h3 h4).cells, ∀ q ∈ (pinch S sh drop h1 h2 h3 h4).cells,
      Walk (pinch S sh drop h1 h2 h3 h4) p q := by
  intro p hp q hq
  have ⟨p1, p2⟩ := List.mem_filter.1 hp
  have ⟨q1, q2⟩ := List.mem_filter.1 hq
  have p2 : sh p = p := by simpa using p2
  have q2 : sh q = q := by simpa using q2
  have key : ∀ {x y}, Walk S x y → Walk (pinch S sh drop h1 h2 h3 h4) (sh x) (sh y) := by
    intro x y h
    induction h with
    | stop _ => exact .stop _
    | step l _ ih =>
      obtain ⟨e, he, k⟩ := l
      cases d : drop e with
      | false =>
        refine .step ⟨e, List.mem_filter.2 ⟨he, by simpa using d⟩, ?_⟩ ih
        rcases k with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by rw [← a]; rfl, by rw [← b]; rfl⟩
        · exact Or.inr ⟨by rw [← a]; rfl, by rw [← b]; rfl⟩
      | true =>
        have := h3 e he d
        rcases k with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b] at this; rw [this]; exact ih
        · rw [a, b] at this; rw [← this]; exact ih
  have := key (w p p1 q q1)
  rwa [p2, q2] at this

/-- Row 0 of the torus as one point. -/
def press (p : Nat × Nat) : Nat × Nat := if p.2 = 0 then (0, 0) else p

/-- The edges inside row 0. -/
def inrow (e : Edge) : Bool := decide (e.1.2 = 0) && decide (e.2 = 0)

/-- The torus with row 0 pressed to one point. Without this point it is the ring with `B` rows. -/
def ring (A B : Nat) : Surface (Nat × Nat) Edge Face :=
  pinch (torus A (B + 1)) press inrow
    (by
      intro p hp
      have u := (mem_places.1 hp).1
      unfold press
      split
      · exact mem_places.2 ⟨Nat.zero_lt_of_lt u, Nat.succ_pos _⟩
      · exact hp)
    (by
      intro p _
      by_cases h : p.2 = 0
      · simp [press, h]
      · simp [press, h])
    (by
      intro e _ d
      simp only [inrow, Bool.and_eq_true, decide_eq_true_eq] at d
      simp [torus, far, press, d.1, d.2])
    (by
      intro g h
      have hh : ∀ p k, p ∈ places A (B + 1) → k ∈ [0, 1, 2] → inrow (p, k) = false →
          g (left (p, k)) = g (right A (B + 1) (p, k)) :=
        fun p k hp hk => h (p, k) (mem_prod.2 ⟨hp, hk⟩)
      apply faces_joined g
      · intro x y hx hy
        have := hh (x, y + 1) 0 (mem_places.2 ⟨hx, hy⟩) (by simp) (by simp [inrow])
        simpa [left, right, bwd] using this
      · intro x y hx hy
        have := hh (x, y) 1 (mem_places.2 ⟨hx, hy⟩) (by simp) (by simp [inrow])
        simpa [left, right] using this
      · intro x y hx hy
        have := hh (x, y) 2 (mem_places.2 ⟨hx, hy⟩) (by simp) (by simp [inrow])
        simpa [left, right] using this)

theorem sm_range_succ (f : Nat → Nat) (n : Nat) :
    sm f (List.range (n + 1)) = f 0 + sm (fun y => f (y + 1)) (List.range n) := by
  rw [List.range_succ_eq_map]
  simp only [sm, sm_map]

theorem ring_euler (A B : Nat) (hA : 0 < A) :
    (ring A B).cells.length + (ring A B).faces.length = (ring A B).edges.length + 1 := by
  have hc : (ring A B).cells.length = B * A + 1 := by
    show ((places A (B + 1)).filter fun p => press p = p).length = _
    rw [length_filter, places, sm_prod, sm_congr (g := fun x => one (x = 0) + B)]
    · rw [sm_add, sm_const, sm_one (x := 0) (List.nodup_range _) (List.mem_range.2 hA)
        fun y _ k => one_neg k, one_pos rfl, List.length_range]
      omega
    · intro x _
      rw [sm_range_succ, sm_congr (g := fun _ => 1), sm_const, List.length_range, Nat.one_mul]
      · congr 1
        by_cases h : x = 0
        · rw [one_pos h, one_pos (by simp [press, h])]
        · rw [one_neg h, one_neg (by simpa [press] using fun k => h k.symm)]
      · intro y _
        exact one_pos (by simp [press])
  have he : (ring A B).edges.length = (2 + 3 * B) * A := by
    show ((prod (places A (B + 1)) [0, 1, 2]).filter fun e => inrow e = false).length = _
    rw [length_filter, sm_prod, places, sm_prod, sm_congr (g := fun _ => 2 + 3 * B), sm_const,
      List.length_range]
    intro x _
    have rest : sm (fun y => sm (fun k => one (inrow ((x, y + 1), k) = false)) [0, 1, 2])
        (List.range B) = 3 * B := by
      rw [sm_congr (g := fun _ => 3), sm_const, List.length_range]
      intro y _
      simp [sm, one, inrow]
    rw [sm_range_succ, rest]
    simp [sm, one, inrow]
  have hf : (ring A B).faces.length = 2 * ((B + 1) * A) := by
    show (prod (places A (B + 1)) [false, true]).length = _
    simp only [places, length_prod, List.length_range, List.length_cons, List.length_nil]
  rw [hc, he, hf]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

end Grids

/-! ## Machines with two parts -/

/-- Two neighboring places of a part with `n` places. A dial (`wraps = true`) also goes from its last
    place to its first. -/
def Near (wraps : Bool) (n i j : Nat) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (wraps = true ∧ ((i + 1 = n ∧ j = 0) ∨ (j + 1 = n ∧ i = 0)))

/-- A machine with two parts that have `A` and `B` places. A part is a dial if its flag `u` or `v` is
    true and a slider otherwise. Any settings may be illegal and any single step between legal settings
    may be blocked. `window` is the name that the player sees. -/
structure Machine (A B : Nat) (u v : Bool) (N : Type) where
  legal : Nat × Nat → Prop
  inside : ∀ {p}, legal p → p.1 < A ∧ p.2 < B
  clear : Nat × Nat → Nat × Nat → Prop
  window : Nat × Nat → N

namespace Machine
variable {A B : Nat} {u v : Bool} {N : Type} (M : Machine A B u v N)

/-- One part moves to a neighboring place. -/
def Turn (p q : Nat × Nat) : Prop :=
  M.legal p ∧ M.legal q ∧ M.clear p q ∧
    ((Near u A p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Near v B p.2 q.2))

/-- What can be reached by playing. -/
inductive Reach : Nat × Nat → Nat × Nat → Prop
  | stop {p} : M.legal p → Reach p p
  | step {p q r} : Reach p q → M.Turn q r → Reach p r

/-- Playing without a change of the name. -/
inductive Quiet : Nat × Nat → Nat × Nat → Prop
  | stop {p} : M.legal p → Quiet p p
  | step {p q r} : M.Turn p q → M.window p = M.window q → Quiet q r → Quiet p r

/-- The next name that the player sees can be `w`. -/
def Direct (p : Nat × Nat) (w : N) : Prop :=
  ∃ q r, M.Quiet p q ∧ M.Turn q r ∧ M.window r = w

/-- **The machine is the puzzle.** The puzzle is a graph `G` on the names. After every play the name can
    only change along the graph, and every move of the graph is available as the next change. -/
structure Plays (start : Nat × Nat) (G : N → N → Prop) : Prop where
  legal : M.legal start
  sound : ∀ p q, M.Reach start p → M.Turn p q → M.window p = M.window q ∨ G (M.window p) (M.window q)
  ready : ∀ p w, M.Reach start p → G (M.window p) w → M.Direct p w

variable {M}

/-- A machine drawn on a surface. -/
theorem drawn {C E F : Type} [DecidableEq C] [DecidableEq E] [DecidableEq F] (S : Surface C E F)
    (lift : Nat × Nat → C) (drop : C → Nat × Nat) (inv : ∀ p, drop (lift p) = p)
    (cells : ∀ p, M.legal p → lift p ∈ S.cells)
    (links : ∀ p q, M.Turn p q → Link S (lift p) (lift q))
    (x d : Nat) (euler : S.cells.length + S.faces.length = S.edges.length + x)
    (joined : ∀ p ∈ S.cells, ∀ q ∈ S.cells, Walk S p q) (e0 : E) {start : Nat × Nat}
    (legal : M.legal start)
    (many : ∀ p, M.Reach start p → ∃ ws : List N, ws.Nodup ∧ ws.length = d ∧
      ∀ w ∈ ws, w ≠ M.window p ∧ M.Direct p w) :
    ∃ t v, 0 < v ∧ d * v ≤ 2 * t ∧ (t + x ≤ v + 1 ∨ t + 3 * x ≤ 3 * v) := by
  let P : C → Prop := fun c => lift (drop c) = c ∧ M.Reach start (drop c)
  let nm : C → N := fun c => M.window (drop c)
  have hP : ∀ {p}, M.Reach start p → P (lift p) := fun {p} h => ⟨by rw [inv], by rw [inv]; exact h⟩
  have quiet : ∀ {p q}, M.Quiet p q → M.Reach start p →
      Same S P nm (lift p) (lift q) ∧ M.Reach start q := by
    intro p q h
    induction h with
    | stop _ => intro r; exact ⟨.stop (hP r), r⟩
    | step t e _ ih =>
      intro r
      have ⟨a, b⟩ := ih (.step r t)
      exact ⟨.step (hP r) (links _ _ t) (by simp only [nm, inv]; exact e) a, b⟩
  apply region_bound (P := P) (nm := nm) x d euler joined (cells _ legal) (hP (.stop legal)) e0
  intro c _ hc
  obtain ⟨ws, nw, lw, h⟩ := many _ hc.2
  refine ⟨ws, nw, lw, fun w hw => ?_⟩
  obtain ⟨ne, q, r, a, b, e⟩ := h w hw
  have ⟨s, k⟩ := quiet a hc.2
  rw [hc.1] at s
  exact ⟨ne, _, _, s, links _ _ b, hP (.step k b), by simp only [nm, inv]; exact e⟩

/-- **At most six next names with two dials.** In every machine with two parts, whatever is blocked and
    however the window is labeled, some setting that can be reached has at most six different names as
    the next one. -/
theorem six_at_most (start : Nat × Nat) (legal : M.legal start) :
    ¬ ∀ p, M.Reach start p → ∃ ws : List N, ws.Nodup ∧ ws.length = 7 ∧
      ∀ w ∈ ws, w ≠ M.window p ∧ M.Direct p w := by
  intro many
  obtain ⟨t, n, h1, h2, h3⟩ := drawn (torus A B) id id (fun _ => rfl)
    (fun p hp => mem_places.2 (M.inside hp)) (by
      intro p q ⟨hp, hq, _, h⟩
      have ⟨p1, p2⟩ := M.inside hp
      have ⟨q1, q2⟩ := M.inside hq
      obtain ⟨x, y⟩ := p
      obtain ⟨x', y'⟩ := q
      simp only at p1 p2 q1 q2
      have edge0 : ∀ i j, i < A → y < B → fwd A i = j → Link (torus A B) (i, y) (j, y) := by
        intro i j hi hy e
        exact ⟨((i, y), 0), mem_prod.2 ⟨mem_places.2 ⟨hi, hy⟩, by simp⟩,
          Or.inl ⟨rfl, by simp [torus, far, e]⟩⟩
      have edge1 : ∀ i j, x < A → i < B → fwd B i = j → Link (torus A B) (x, i) (x, j) := by
        intro i j hx hi e
        exact ⟨((x, i), 1), mem_prod.2 ⟨mem_places.2 ⟨hx, hi⟩, by simp⟩,
          Or.inl ⟨rfl, by simp [torus, far, e]⟩⟩
      rcases h with ⟨h, e⟩ | ⟨e, h⟩
      · simp only at h e
        subst e
        rcases h with h | h | ⟨_, h | h⟩
        · exact edge0 x x' p1 p2 (by unfold fwd; split <;> omega)
        · exact (edge0 x' x q1 p2 (by unfold fwd; split <;> omega)).symm
        · exact edge0 x x' p1 p2 (by unfold fwd; split <;> omega)
        · exact (edge0 x' x q1 p2 (by unfold fwd; split <;> omega)).symm
      · simp only at h e
        subst e
        rcases h with h | h | ⟨_, h | h⟩
        · exact edge1 y y' p1 p2 (by unfold fwd; split <;> omega)
        · exact (edge1 y' y p1 q2 (by unfold fwd; split <;> omega)).symm
        · exact edge1 y y' p1 p2 (by unfold fwd; split <;> omega)
        · exact (edge1 y' y p1 q2 (by unfold fwd; split <;> omega)).symm)
    0 7 (torus_euler A B) (torus_walk A B) ((0, 0), 0) legal many
  omega

end Machine

/-- **At most five next names as soon as one part is a slider.** The second part is a slider, the first
    is a slider or a dial. Whatever is blocked and however the window is labeled, some setting that can
    be reached has at most five different names as the next one. -/
theorem Machine.five_at_most {A B : Nat} {u : Bool} {N : Type} {M : Machine A B u false N}
    (start : Nat × Nat) (legal : M.legal start) :
    ¬ ∀ p, M.Reach start p → ∃ ws : List N, ws.Nodup ∧ ws.length = 6 ∧
      ∀ w ∈ ws, w ≠ M.window p ∧ M.Direct p w := by
  intro many
  have hA : 0 < A := Nat.zero_lt_of_lt (M.inside legal).1
  have cell : ∀ {x y}, x < A → y < B → (x, y + 1) ∈ (ring A B).cells := by
    intro x y hx hy
    exact List.mem_filter.2 ⟨mem_places.2 ⟨hx, Nat.succ_lt_succ hy⟩, by simp [press]⟩
  obtain ⟨t, n, h1, h2, h3⟩ := Machine.drawn (M := M) (ring A B) (fun p => (p.1, p.2 + 1))
    (fun p => (p.1, p.2 - 1)) (fun _ => rfl)
    (fun p hp => cell (M.inside hp).1 (M.inside hp).2) (by
      intro p q ⟨hp, hq, _, h⟩
      have ⟨p1, p2⟩ := M.inside hp
      have ⟨q1, q2⟩ := M.inside hq
      obtain ⟨x, y⟩ := p
      obtain ⟨x', y'⟩ := q
      simp only at p1 p2 q1 q2
      have edge0 : ∀ i j, i < A → y < B → fwd A i = j → Link (ring A B) (i, y + 1) (j, y + 1) := by
        intro i j hi hy e
        refine ⟨((i, y + 1), 0), List.mem_filter.2
          ⟨mem_prod.2 ⟨mem_places.2 ⟨hi, Nat.succ_lt_succ hy⟩, by simp⟩, by simp [inrow]⟩, Or.inl ⟨?_, ?_⟩⟩
        · simp [ring, pinch, torus, press]
        · simp [ring, pinch, torus, far, press, e]
      have edge1 : ∀ i, x < A → i + 1 < B → Link (ring A B) (x, i + 1) (x, i + 1 + 1) := by
        intro i hx hi
        refine ⟨((x, i + 1), 1), List.mem_filter.2
          ⟨mem_prod.2 ⟨mem_places.2 ⟨hx, by show i + 1 < B + 1; omega⟩, by simp⟩, by simp [inrow]⟩,
          Or.inl ⟨?_, ?_⟩⟩
        · simp [ring, pinch, torus, press]
        · have : i + 1 ≠ B := by omega
          simp [ring, pinch, torus, far, press, fwd, this]
      rcases h with ⟨h, e⟩ | ⟨e, h⟩
      · simp only at h e
        subst e
        rcases h with h | h | ⟨_, h | h⟩
        · exact edge0 x x' p1 p2 (by unfold fwd; split <;> omega)
        · exact (edge0 x' x q1 p2 (by unfold fwd; split <;> omega)).symm
        · exact edge0 x x' p1 p2 (by unfold fwd; split <;> omega)
        · exact (edge0 x' x q1 p2 (by unfold fwd; split <;> omega)).symm
      · simp only at h e
        subst e
        rcases h with h | h | ⟨h, _⟩
        · subst h; exact edge1 y p1 q2
        · subst h; exact (edge1 y' p1 p2).symm
        · exact absurd h (by decide))
    1 6 (ring_euler A B hA) (pinch_walk (torus_walk A (B + 1))) ((0, 0), 0) legal many
  omega

/-! ## Puzzles that separate dials from sliders -/

/-- **Six neighbors are too many for a slider.** A machine with two parts of which one is a slider never
    plays a puzzle in which every name has at least six neighbors. -/
theorem no_slider_machine {A B : Nat} {u : Bool} {N : Type} (M : Machine A B u false N)
    (G : N → N → Prop) (loops : ∀ a, ¬ G a a)
    (six : ∀ a, ∃ ws : List N, ws.Nodup ∧ ws.length = 6 ∧ ∀ w ∈ ws, G a w) (start : Nat × Nat) :
    ¬ M.Plays start G := by
  intro h
  apply Machine.five_at_most start h.legal
  intro p hp
  obtain ⟨ws, a, b, c⟩ := six (M.window p)
  exact ⟨ws, a, b, fun w hw => ⟨fun e => loops _ (e ▸ c w hw), h.ready p w hp (c w hw)⟩⟩

/-- **Seven neighbors are too many for two dials.** -/
theorem no_two_part_machine {A B : Nat} {u v : Bool} {N : Type} (M : Machine A B u v N)
    (G : N → N → Prop) (loops : ∀ a, ¬ G a a)
    (seven : ∀ a, ∃ ws : List N, ws.Nodup ∧ ws.length = 7 ∧ ∀ w ∈ ws, G a w) (start : Nat × Nat) :
    ¬ M.Plays start G := by
  intro h
  apply Machine.six_at_most start h.legal
  intro p hp
  obtain ⟨ws, a, b, c⟩ := seven (M.window p)
  exact ⟨ws, a, b, fun w hw => ⟨fun e => loops _ (e ▸ c w hw), h.ready p w hp (c w hw)⟩⟩

/-- Every two different rooms are joined. -/
def Rooms (n : Nat) : Fin n → Fin n → Prop := fun a b => a ≠ b

/-- **Seven rooms need two dials.** No machine with two sliders, or with a dial and a slider, of any size,
    with any blocked settings and steps and any window, plays seven rooms joined two by two. -/
theorem seven_rooms_need_two_dials {A B : Nat} {u : Bool} (M : Machine A B u false (Fin 7))
    (start : Nat × Nat) : ¬ M.Plays start (Rooms 7) := by
  apply no_slider_machine M _ (fun a h => h rfl)
  intro a
  refine ⟨[0, 1, 2, 3, 4, 5, 6].filter fun b => a ≠ b, nodup_filter _ (by decide), ?_, ?_⟩
  · revert a; decide
  · intro w hw
    simpa using (List.mem_filter.1 hw).2

/-- **Eight rooms are too many for two parts**, with any size, any rules and any window. -/
theorem eight_rooms_need_more {A B : Nat} {u v : Bool} (M : Machine A B u v (Fin 8))
    (start : Nat × Nat) : ¬ M.Plays start (Rooms 8) := by
  apply no_two_part_machine M _ (fun a h => h rfl)
  intro a
  refine ⟨[0, 1, 2, 3, 4, 5, 6, 7].filter fun b => a ≠ b, nodup_filter _ (by decide), ?_, ?_⟩
  · revert a; decide
  · intro w hw
    simpa using (List.mem_filter.1 hw).2

/-! ## Explicit machines -/

/-- Two free parts behind a window. All settings are legal and nothing is blocked. -/
def freeParts (A B : Nat) (u v : Bool) {N : Type} (name : Nat × Nat → N) : Machine A B u v N where
  legal := fun p => p.1 < A ∧ p.2 < B
  inside := fun h => h
  clear := fun _ _ => True
  window := name

/-- The neighboring places of place `i`. -/
def nexts (wraps : Bool) (n i : Nat) : List Nat :=
  (if i + 1 < n then [i + 1] else if wraps then [0] else []) ++
  (if 0 < i then [i - 1] else if wraps then [n - 1] else [])

theorem nexts_near {wraps : Bool} {n i j : Nat} (h : i < n) (k : j ∈ nexts wraps n i) :
    j < n ∧ Near wraps n i j := by
  unfold nexts at k
  unfold Near
  rcases List.mem_append.1 k with k | k
  · split at k
    · have := List.mem_singleton.1 k; omega
    · cases wraps with
      | false => exact absurd k (List.not_mem_nil _)
      | true =>
        have := List.mem_singleton.1 k
        refine ⟨by omega, Or.inr (Or.inr ⟨rfl, Or.inl ⟨by omega, this⟩⟩)⟩
  · split at k
    · have := List.mem_singleton.1 k; omega
    · cases wraps with
      | false => exact absurd k (List.not_mem_nil _)
      | true =>
        have := List.mem_singleton.1 k
        refine ⟨by omega, Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)⟩

/-- All settings one step away. -/
def moves (A B : Nat) (u v : Bool) (p : Nat × Nat) : List (Nat × Nat) :=
  (nexts u A p.1).map (fun i => (i, p.2)) ++ (nexts v B p.2).map (fun j => (p.1, j))

section Check
variable {A B : Nat} {u v : Bool} {n : Nat} (name : Nat × Nat → Fin n)

theorem moves_turn {p q : Nat × Nat} (h : p.1 < A ∧ p.2 < B) (k : q ∈ moves A B u v p) :
    (freeParts A B u v name).Turn p q := by
  rcases List.mem_append.1 k with k | k
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 k
    have ⟨a, b⟩ := nexts_near h.1 hi
    rw [← e]
    exact ⟨h, ⟨a, h.2⟩, trivial, Or.inl ⟨b, rfl⟩⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 k
    have ⟨a, b⟩ := nexts_near h.2 hi
    rw [← e]
    exact ⟨h, ⟨h.1, a⟩, trivial, Or.inr ⟨rfl, b⟩⟩

/-- Can the next name be `w`, after at most `k` steps that keep the name? The search does not step back
    to the last setting `o`. -/
def direct (A B : Nat) (u v : Bool) : Nat → Nat × Nat → Nat × Nat → Fin n → Bool
  | 0, _, p, w => (moves A B u v p).any fun q => name q == w
  | k + 1, o, p, w => (moves A B u v p).any fun q =>
      name q == w || (name p == name q && (!(q == o) && direct A B u v k p q w))

/-- Do at most `k` steps that keep the name lead from `p` to `q`? -/
def quiet (A B : Nat) (u v : Bool) : Nat → Nat × Nat → Nat × Nat → Bool
  | 0, p, q => p == q
  | k + 1, p, q => p == q || (moves A B u v p).any fun r => name p == name r && quiet A B u v k r q

theorem direct_sound : ∀ k o p w, p.1 < A ∧ p.2 < B → direct name A B u v k o p w = true →
    (freeParts A B u v name).Direct p w := by
  intro k
  induction k with
  | zero =>
    intro o p w h t
    obtain ⟨q, hq, e⟩ := List.any_eq_true.1 t
    exact ⟨p, q, .stop h, moves_turn name h hq, by simpa using e⟩
  | succ k ih =>
    intro o p w h t
    obtain ⟨q, hq, e⟩ := List.any_eq_true.1 t
    have turn := moves_turn name h hq
    rcases Bool.or_eq_true _ _ ▸ e with e | e
    · exact ⟨p, q, .stop h, turn, by simpa using e⟩
    · have ⟨e1, e2⟩ := (Bool.and_eq_true _ _).mp e
      obtain ⟨a, b, c, d⟩ := ih p q w turn.2.1 ((Bool.and_eq_true _ _).mp e2).2
      exact ⟨a, b, .step turn (by simpa using e1) c, d⟩

theorem quiet_sound : ∀ k p q, p.1 < A ∧ p.2 < B → quiet name A B u v k p q = true →
    (freeParts A B u v name).Quiet p q := by
  intro k
  induction k with
  | zero =>
    intro p q h t
    have : p = q := by simpa [quiet] using t
    rw [← this]; exact .stop h
  | succ k ih =>
    intro p q h t
    rcases Bool.or_eq_true _ _ ▸ t with e | e
    · have : p = q := by simpa using e
      rw [← this]; exact .stop h
    · obtain ⟨r, hr, e⟩ := List.any_eq_true.1 e
      have ⟨e1, e2⟩ := (Bool.and_eq_true _ _).mp e
      have turn := moves_turn name h hr
      exact .step turn (by simpa using e1) (ih r q turn.2.1 e2)

/-- From every setting every other name can come next. -/
def allRooms (A B : Nat) (u v : Bool) (k : Nat) : Bool :=
  (places A B).all fun p => (List.range n).all fun w =>
    (name p).val == w || (if h : w < n then direct name A B u v k p p ⟨w, h⟩ else true)

/-- Settings with the same name are joined without a change of the name. -/
def onePlace (A B : Nat) (u v : Bool) (k : Nat) : Bool :=
  (places A B).all fun p => (places A B).all fun q => !(name p == name q) || quiet name A B u v k p q

theorem rooms_of_check (k : Nat) (h : allRooms name A B u v k = true) (start : Nat × Nat)
    (hs : start.1 < A ∧ start.2 < B) : (freeParts A B u v name).Plays start (Rooms n) where
  legal := hs
  sound := fun p q _ _ => Classical.em _
  ready := by
    intro p w r ne
    have hp : p.1 < A ∧ p.2 < B := by
      cases r with
      | stop h => exact h
      | step _ t => exact t.2.1
    have := List.all_eq_true.1 (List.all_eq_true.1 h p (mem_places.2 hp)) w.val (List.mem_range.2 w.isLt)
    rcases Bool.or_eq_true _ _ ▸ this with e | e
    · exact absurd (Fin.ext (by simpa using e)) ne
    · rw [dif_pos w.isLt] at e
      exact direct_sound name k p p w hp e

theorem place_of_check (k : Nat) (h : onePlace name A B u v k = true) (p q : Nat × Nat)
    (hp : p.1 < A ∧ p.2 < B) (hq : q.1 < A ∧ q.2 < B) (e : name p = name q) :
    (freeParts A B u v name).Quiet p q := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h p (mem_places.2 hp)) q (mem_places.2 hq)
  rcases Bool.or_eq_true _ _ ▸ this with k | k
  · rw [e] at k; simp at k
  · exact quiet_sound name _ p q hp k

end Check

/-- Read a table with one row for each place of the first part. -/
def read (n : Nat) (rows : List (List (Fin (n + 1)))) (p : Nat × Nat) : Fin (n + 1) :=
  (rows.getD p.1 []).getD p.2 0

/-- Seven rooms on two dials with four and six clicks. -/
def sevenTable : Nat × Nat → Fin 7 := read 6
  [[0, 1, 1, 2, 2, 0],
   [3, 3, 2, 2, 4, 4],
   [5, 6, 6, 4, 4, 5],
   [0, 0, 1, 1, 5, 5]]

/-- Four rooms on two sliders with three places each. -/
def fourTable : Nat × Nat → Fin 4 := read 3
  [[2, 2, 0],
   [2, 3, 0],
   [2, 1, 1]]

/-- Six rooms on two sliders with six and eight places. Every name is shown at two separate places,
    which are opposite corners of an icosahedron. -/
def sixTable : Nat × Nat → Fin 6 := read 5
  [[0, 1, 1, 1, 1, 2, 2, 0],
   [0, 5, 3, 3, 4, 4, 2, 0],
   [0, 5, 2, 0, 0, 5, 2, 0],
   [0, 5, 2, 1, 1, 5, 3, 0],
   [0, 5, 4, 4, 3, 3, 3, 0],
   [0, 0, 0, 0, 0, 0, 0, 0]]

/-- **Two dials play seven rooms joined two by two.** Four clicks on one dial and six on the other
    suffice, nothing is blocked, and each name has one connected place. -/
theorem seven_rooms_on_two_dials (start : Nat × Nat) (h : start.1 < 4 ∧ start.2 < 6) :
    (freeParts 4 6 true true sevenTable).Plays start (Rooms 7) ∧
    ∀ p q : Nat × Nat, p.1 < 4 ∧ p.2 < 6 → q.1 < 4 ∧ q.2 < 6 → sevenTable p = sevenTable q →
      (freeParts 4 6 true true sevenTable).Quiet p q :=
  ⟨rooms_of_check _ 3 (by decide) start h, place_of_check _ 3 (by decide)⟩

/-- **Two sliders play four rooms joined two by two** with three places each and one place for each
    name. -/
theorem four_rooms_on_two_sliders (start : Nat × Nat) (h : start.1 < 3 ∧ start.2 < 3) :
    (freeParts 3 3 false false fourTable).Plays start (Rooms 4) ∧
    ∀ p q : Nat × Nat, p.1 < 3 ∧ p.2 < 3 → q.1 < 3 ∧ q.2 < 3 → fourTable p = fourTable q →
      (freeParts 3 3 false false fourTable).Quiet p q :=
  ⟨rooms_of_check _ 3 (by decide) start h, place_of_check _ 3 (by decide)⟩

set_option maxHeartbeats 2000000 in
/-- **Two sliders with a window that repeats names play six rooms joined two by two.** So seven in
    `seven_rooms_need_two_dials` is the exact number. -/
theorem six_rooms_on_two_sliders (start : Nat × Nat) (h : start.1 < 6 ∧ start.2 < 8) :
    (freeParts 6 8 false false sixTable).Plays start (Rooms 6) :=
  rooms_of_check _ 18 (by decide) start h

end TwoDials

#print axioms TwoDials.seven_rooms_need_two_dials
#print axioms TwoDials.eight_rooms_need_more
#print axioms TwoDials.no_slider_machine
#print axioms TwoDials.no_two_part_machine
#print axioms TwoDials.seven_rooms_on_two_dials
#print axioms TwoDials.four_rooms_on_two_sliders
#print axioms TwoDials.six_rooms_on_two_sliders
