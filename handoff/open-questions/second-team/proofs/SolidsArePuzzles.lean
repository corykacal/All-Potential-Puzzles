-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Solid objects and puzzles whose moves can be undone are the same thing

This file proves the abstract part of the statement that every object made of solid parts is a
finite puzzle, and that every puzzle whose moves can be undone is such an object.

**What the words mean.** `P` is the set of poses of an object: one pose says where every part is
and how it is turned, hidden parts included. `Motion T P` is a family of motions. A motion is a
function from time to poses, looked at between two times. The family must contain the motions that
stand still, and it must be closed under cutting a piece out, joining two motions end to end,
starting earlier or later, and running backwards. All continuous paths in a set have these
properties, and so have all semialgebraic paths. All parts may move and turn at once.
Time `T` is any ordered commutative group, for example the real numbers.
A reading `r : P → L` gives every pose a label.
`Shows f s t k v` says that `f` takes exactly the values `v 0, ..., v k` in this order, each on one
unbroken stretch of time, and that two values in a row differ. So there are exactly `k` changes.
A stretch may be a single moment.
A position (`Pos`) is a class of poses that can be joined by a motion without a change of reading.
Two positions are neighbours (`Adj`) if some motion between them changes the reading exactly once.

**What is proved.**
* `solid_is_puzzle`. For any two poses `p`, `q` and any list of positions `v 0, ..., v k` there is a
  motion from `p` to `q` with exactly `k` changes of reading that passes these positions, exactly
  when the list is a walk of `k` moves from the position of `p` to the position of `q`.
* `readings_are_walks`. The same for the labels alone, which is what a player sees.
* `one_play`, `every_motion_plays`. If the reading of every motion changes finitely often, then
  every motion is exactly one play: the number of moves and the positions are determined.
* `undo`, `move_shows`. Every move can be undone, and every move changes the label.
* `every_graph_is_one`. Conversely, every graph with two-way moves, finite or not, with labels that
  change along every move, is the puzzle of such a family of motions.
* `same_puzzle`. A change of shape that carries motions to motions and keeps the readings keeps the
  puzzle. `between`. If a tight and a loose object have the same plays, then so has every object
  whose free poses lie between theirs.
* `pos_both`, `moves_both`. Two objects side by side: a position of the pair is a pair of positions,
  and a move of the pair is a move of one of them, or a move of both at the same moment. The last
  needs arrows in the same direction (`Arrow`). `sharp_int` shows that the hypothesis `Sharp` on
  time holds for the whole numbers. For the real numbers it is the least upper bound property.
* `forced_is_puzzle`. If some parts can also fall from one pose of rest to another, by any law, then
  the plays are exactly the routes in one graph with two-way moves and one-way moves.

**What is not proved here.** There are no real numbers, no solids and no semialgebraic sets in this
file. That the free poses of finitely many polyhedra satisfy the hypotheses, that there are only
finitely many positions, and that a part in a housing of tunnels gives every finite graph are
written proofs in `research/universal/solids_are_puzzles.md`. Lean 4.12, core library only.
-/

namespace SolidsArePuzzles

open Classical

/-! ### Time -/

/-- A clock: an ordered commutative group. The real numbers are one, the whole numbers too. -/
class Clock (T : Type) where
  le : T → T → Prop
  add : T → T → T
  neg : T → T
  zero : T
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le : ∀ {a b} c, le a b → le (add a c) (add b c)
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

instance : Clock Int where
  le := (· ≤ ·)
  add := (· + ·)
  neg := (- ·)
  zero := 0
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le := fun c h => Int.add_le_add_right h c
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg

namespace Clock
variable {T : Type} [Clock T]

/-- Time minus an amount. -/
def sub (a c : T) : T := add a (neg c)

theorem sub_add (a c : T) : sub (add a c) c = a := by
  unfold sub; rw [add_assoc, add_neg, add_zero]

theorem add_sub (a c : T) : add (sub a c) c = a := by
  unfold sub; rw [add_assoc, add_comm (neg c), add_neg, add_zero]

theorem sub_le {a b : T} (c : T) (h : le a b) : le (sub a c) (sub b c) := add_le _ h

theorem neg_neg (a : T) : neg (neg a) = a := by
  have h := add_neg (neg a)
  have : add a (add (neg a) (neg (neg a))) = a := by rw [h, add_zero]
  rw [← add_assoc, add_neg, add_comm, add_zero] at this
  exact this

theorem neg_le {a b : T} (h : le a b) : le (neg b) (neg a) := by
  have h1 := add_le (add (neg a) (neg b)) h
  rw [← add_assoc, add_neg, add_comm zero, add_zero, add_comm (neg a), ← add_assoc, add_neg,
    add_comm zero, add_zero] at h1
  exact h1

theorem le_neg {a b : T} (h : le (neg b) a) : le (neg a) b := by
  have := neg_le h; rwa [neg_neg] at this

theorem neg_le' {a b : T} (h : le a (neg b)) : le b (neg a) := by
  have := neg_le h; rwa [neg_neg] at this

end Clock

open Clock

variable {T : Type} [Clock T] {P : Type} {L : Type} {W : Type}

/-- `x` lies between `s` and `t`, ends included. -/
def In (s t x : T) : Prop := le s x ∧ le x t

/-! ### Motions -/

/-- A family of motions through poses `P`. `Ok s t f` says: `f`, looked at from time `s` to time
`t`, is a possible motion. The five rules hold for continuous paths in any space, for
semialgebraic paths, and for step by step paths. -/
structure Motion (T : Type) [Clock T] (P : Type) where
  Ok : T → T → (T → P) → Prop
  order : ∀ {s t f}, Ok s t f → le s t
  rest : ∀ {s t} (p : P), le s t → Ok s t fun _ => p
  cut : ∀ {s t f s' t'}, Ok s t f → le s s' → le s' t' → le t' t → Ok s' t' f
  glue : ∀ {s m t f g}, Ok s m f → Ok m t g → f m = g m →
    Ok s t fun x => if le x m then f x else g x
  shift : ∀ {s t f} (c : T), Ok s t f → Ok (add s c) (add t c) fun x => f (sub x c)
  back : ∀ {s t f}, Ok s t f → Ok (neg t) (neg s) fun x => f (neg x)

/-- **Exactly `k` changes.** From time `s` to time `t` the function `f` takes the values
`v 0, v 1, ..., v k` in this order, each on one unbroken stretch of time (one moment is allowed),
and two values in a row differ. `n x` is the number of changes before or at time `x`. -/
def Shows (f : T → W) (s t : T) (k : Nat) (v : Nat → W) : Prop :=
  ∃ n : T → Nat, n s = 0 ∧ n t = k ∧
    (∀ x y, le s x → le x y → le y t → n x ≤ n y) ∧
    (∀ j, j ≤ k → ∃ x, In s t x ∧ n x = j) ∧
    (∀ x, In s t x → f x = v (n x)) ∧
    ∀ j, j < k → v j ≠ v (j + 1)

/-- **A motion has only one play.** The number of changes and the values are determined. -/
theorem one_play {f : T → W} {s t : T} {k k' : Nat} {v v' : Nat → W}
    (a : Shows f s t k v) (b : Shows f s t k' v') : k = k' ∧ ∀ j, j ≤ k → v j = v' j := by
  have key : ∀ {k : Nat} {v v' : Nat → W} {n n' : T → Nat},
      (∀ x y, le s x → le x y → le y t → n x ≤ n y) →
      (∀ j, j ≤ k → ∃ x, In s t x ∧ n x = j) →
      (∀ x, In s t x → f x = v (n x)) → (∀ j, j < k → v j ≠ v (j + 1)) →
      (∀ x, In s t x → n x ≤ k) →
      (∀ x y, le s x → le x y → le y t → n' x ≤ n' y) →
      (∀ x, In s t x → f x = v' (n' x)) →
      ∀ m x, In s t x → n x = m → m ≤ n' x := by
    intro k v v' n n' mono onto val diff top mono' val' m
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro x ix nx
      have hk := top x ix
      obtain ⟨y, iy, ny⟩ := onto m (by omega)
      have yx : le y x := by
        rcases le_total y x with h | h
        · exact h
        · have := mono x y ix.1 h iy.2; omega
      have h1 := ih y iy ny
      have h2 := mono' y x iy.1 yx ix.2
      have : n' y ≠ n' x := by
        intro e
        have e1 := val y iy; have e2 := val x ix
        have e3 := val' y iy; have e4 := val' x ix
        rw [ny] at e1; rw [nx] at e2; rw [e, ← e4] at e3
        exact diff m (by omega) (by rw [← e1, ← e2, e3])
      omega
  obtain ⟨n, _, nk, mono, onto, val, diff⟩ := a
  obtain ⟨n', _, nk', mono', onto', val', diff'⟩ := b
  have st : le s t := by
    obtain ⟨x, ix, _⟩ := onto 0 (by omega)
    exact le_trans ix.1 ix.2
  have top : ∀ x, In s t x → n x ≤ k := fun x ix => nk ▸ mono x t ix.1 ix.2 (le_refl _)
  have top' : ∀ x, In s t x → n' x ≤ k' := fun x ix => nk' ▸ mono' x t ix.1 ix.2 (le_refl _)
  have up := key (k := k) mono onto val diff top mono' val'
  have down := key (k := k') mono' onto' val' diff' top' mono val
  have same : ∀ x, In s t x → n x = n' x := fun x ix =>
    Nat.le_antisymm (up _ x ix rfl) (down _ x ix rfl)
  refine ⟨by rw [← nk, ← nk']; exact same t ⟨st, le_refl _⟩, fun j hj => ?_⟩
  obtain ⟨x, ix, nx⟩ := onto j hj
  have e1 := val x ix; have e2 := val' x ix
  rw [nx] at e1; rw [← same x ix, nx] at e2
  rw [← e1, ← e2]

/-- Only the values between the two times and up to the last change matter. -/
theorem Shows.congr {f g : T → W} {s t : T} {k : Nat} {v w : Nat → W} (a : Shows f s t k v)
    (e : ∀ x, In s t x → f x = g x) (h : ∀ j, j ≤ k → v j = w j) : Shows g s t k w := by
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  refine ⟨n, n0, nk, mono, onto, fun x ix => ?_, fun j hj => ?_⟩
  · rw [← e x ix, val x ix]
    exact h _ (nk ▸ mono x t ix.1 ix.2 (le_refl _))
  · rw [← h j (by omega), ← h (j + 1) (by omega)]; exact diff j hj

/-- Two lists of values, one after the other. The last of the first is the first of the second. -/
def join (k : Nat) (v w : Nat → W) : Nat → W := fun j => if j ≤ k then v j else w (j - k)

theorem Shows.glue {f g : T → W} {s m t : T} {k l : Nat} {v w : Nat → W}
    (sm : le s m) (mt : le m t)
    (a : Shows f s m k v) (b : Shows g m t l w) (e : f m = g m) :
    Shows (fun x => if le x m then f x else g x) s t (k + l) (join k v w) := by
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  obtain ⟨n', n0', nk', mono', onto', val', diff'⟩ := b
  have meet : v k = w 0 := by
    have h1 := val m ⟨sm, le_refl _⟩; have h2 := val' m ⟨le_refl _, mt⟩
    rw [nk] at h1; rw [n0'] at h2; rw [← h1, ← h2, e]
  have after : ∀ {x}, ¬ le x m → le m x := fun {x} h => (le_total x m).resolve_left h
  have top : ∀ x, le s x → le x m → n x ≤ k := fun x h1 h2 => nk ▸ mono x m h1 h2 (le_refl _)
  refine ⟨fun x => if le x m then n x else k + n' x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sm, n0]
  · by_cases h : le t m
    · have : t = m := le_antisymm h mt
      subst this
      simp only [h, if_true, nk]
      rw [n0'] at nk'; omega
    · simp [h, nk']
  · intro x y sx xy yt
    by_cases hy : le y m
    · simp only [hy, le_trans xy hy, if_true]; exact mono x y sx xy hy
    · by_cases hx : le x m
      · simp only [hx, hy, if_true, if_false]; have := top x sx hx; omega
      · simp only [hx, hy, if_false]
        have := mono' x y (after hx) xy yt; omega
  · intro j hj
    by_cases h : j ≤ k
    · obtain ⟨x, ix, nx⟩ := onto j h
      exact ⟨x, ⟨ix.1, le_trans ix.2 mt⟩, by simp [ix.2, nx]⟩
    · obtain ⟨x, ix, nx⟩ := onto' (j - k) (by omega)
      refine ⟨x, ⟨le_trans sm ix.1, ix.2⟩, ?_⟩
      have : ¬ le x m := by
        intro h'
        have : x = m := le_antisymm h' ix.1
        subst this; rw [n0'] at nx; omega
      simp only [this, if_false]; omega
  · intro x ix
    by_cases h : le x m
    · simp only [h, if_true, join, top x ix.1 h]; exact val x ⟨ix.1, h⟩
    · simp only [h, if_false, join]
      rw [val' x ⟨after h, ix.2⟩]
      by_cases z : n' x = 0
      · simp [z, meet]
      · have : ¬ k + n' x ≤ k := by omega
        simp only [this, if_false]; congr 1; omega
  · intro j hj
    unfold join
    by_cases h : j + 1 ≤ k
    · simp only [h, show j ≤ k by omega, if_true]; exact diff j (by omega)
    · by_cases h' : j ≤ k
      · have : j = k := by omega
        subst this
        simp only [h, Nat.le_refl, if_true, if_false, meet]
        rw [show j + 1 - j = 0 + 1 by omega]
        exact diff' 0 (by omega)
      · simp only [h, h', if_false]
        rw [show j + 1 - k = (j - k) + 1 by omega]
        exact diff' (j - k) (by omega)

theorem Shows.shift {f : T → W} {s t : T} {k : Nat} {v : Nat → W} (c : T) (a : Shows f s t k v) :
    Shows (fun x => f (sub x c)) (add s c) (add t c) k v := by
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  have down : ∀ {x}, In (add s c) (add t c) x → In s t (sub x c) := fun {x} h =>
    ⟨by have := sub_le c h.1; rwa [sub_add] at this, by have := sub_le c h.2; rwa [sub_add] at this⟩
  refine ⟨fun x => n (sub x c), by show n _ = 0; rw [sub_add, n0],
    by show n _ = k; rw [sub_add, nk], ?_, ?_, ?_, diff⟩
  · intro x y sx xy yt
    exact mono _ _ (down ⟨sx, le_trans xy yt⟩).1 (sub_le c xy) (down ⟨le_trans sx xy, yt⟩).2
  · intro j hj
    obtain ⟨x, ix, nx⟩ := onto j hj
    exact ⟨add x c, ⟨add_le c ix.1, add_le c ix.2⟩, by show n _ = j; rw [sub_add, nx]⟩
  · intro x ix; exact val _ (down ix)

theorem Shows.back {f : T → W} {s t : T} {k : Nat} {v : Nat → W} (a : Shows f s t k v) :
    Shows (fun x => f (neg x)) (neg t) (neg s) k fun j => v (k - j) := by
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  have flip : ∀ {x}, In (neg t) (neg s) x → In s t (neg x) := fun h => ⟨neg_le' h.2, le_neg h.1⟩
  have top : ∀ x, In s t x → n x ≤ k := fun x ix => nk ▸ mono x t ix.1 ix.2 (le_refl _)
  refine ⟨fun x => k - n (neg x), by show k - n _ = 0; rw [neg_neg, nk]; omega,
    by show k - n _ = k; rw [neg_neg, n0]; omega, ?_, ?_, ?_, ?_⟩
  · intro x y sx xy yt
    have := mono (neg y) (neg x) (neg_le' yt) (neg_le xy) (le_neg sx)
    show k - _ ≤ k - _
    omega
  · intro j hj
    obtain ⟨x, ix, nx⟩ := onto (k - j) (by omega)
    exact ⟨neg x, ⟨neg_le ix.2, neg_le ix.1⟩, by show k - n _ = j; rw [neg_neg, nx]; omega⟩
  · intro x ix
    show f (neg x) = v (k - (k - n (neg x)))
    rw [val _ (flip ix)]
    have := top _ (flip ix)
    congr 1; omega
  · intro j hj e
    have := diff (k - (j + 1)) (by omega)
    rw [show k - (j + 1) + 1 = k - j by omega] at this
    exact this e.symm

/-! ### What a player can see -/

/-- There is a motion from `p` to `q` along which `o` shows exactly `v 0, ..., v k`. -/
def Sees (M : Motion T P) (o : P → W) (p q : P) (k : Nat) (v : Nat → W) : Prop :=
  ∃ s t f, M.Ok s t f ∧ f s = p ∧ f t = q ∧ Shows (fun x => o (f x)) s t k v

variable {M : Motion T P} {o : P → W}

theorem Sees.congr {p q : P} {k : Nat} {v w : Nat → W} (a : Sees M o p q k v)
    (h : ∀ j, j ≤ k → v j = w j) : Sees M o p q k w := by
  obtain ⟨s, t, f, ok, fs, ft, sh⟩ := a
  exact ⟨s, t, f, ok, fs, ft, sh.congr (fun _ _ => rfl) h⟩

theorem Sees.stay (M : Motion T P) (o : P → W) (p : P) : Sees M o p p 0 fun _ => o p := by
  refine ⟨zero, zero, fun _ => p, M.rest _ (le_refl _), rfl, rfl, fun _ => 0, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intros; exact Nat.le_refl _
  · intro j hj; exact ⟨zero, ⟨le_refl _, le_refl _⟩, by show 0 = j; omega⟩
  · intros; rfl
  · intro j hj; omega

theorem Sees.trans {p q u : P} {k l : Nat} {v w : Nat → W} (a : Sees M o p q k v)
    (b : Sees M o q u l w) : Sees M o p u (k + l) (join k v w) := by
  obtain ⟨s, m, f, ok, fs, fm, sh⟩ := a
  obtain ⟨m', t', g, ok', gm, gt, sh'⟩ := b
  have ok2 := M.shift (sub m m') ok'
  have sh2 := sh'.shift (sub m m')
  have em : add m' (sub m m') = m := by rw [add_comm, add_sub]
  rw [em] at ok2 sh2
  have gm' : g (sub m (sub m m')) = q := by
    rw [show sub m (sub m m') = m' by
      have := sub_add m' (sub m m'); rwa [em] at this, gm]
  have meet : f m = g (sub m (sub m m')) := by rw [fm, gm']
  have glued := M.glue ok ok2 meet
  have shg := Shows.glue (M.order ok) (M.order ok2) sh sh2 (by simp only [meet])
  refine ⟨s, _, _, glued, by simp [M.order ok, fs], ?_, shg.congr (fun x _ => ?_) fun _ _ => rfl⟩
  · by_cases h : le (add t' (sub m m')) m
    · have e : add t' (sub m m') = m := le_antisymm h (M.order ok2)
      have : t' = m' := by
        have e1 := sub_add t' (sub m m'); have e2 := sub_add m' (sub m m')
        rw [e] at e1; rw [em] at e2; rw [← e1, e2]
      simp only [h, if_true]
      rw [e, fm, ← gt, this, gm]
    · simp only [h, if_false]; rw [sub_add, gt]
  · by_cases h : le x m <;> simp [h]

theorem Sees.symm {p q : P} {k : Nat} {v : Nat → W} (a : Sees M o p q k v) :
    Sees M o q p k fun j => v (k - j) := by
  obtain ⟨s, t, f, ok, fs, ft, sh⟩ := a
  exact ⟨neg t, neg s, _, M.back ok, by rw [neg_neg, ft], by rw [neg_neg, fs], sh.back⟩

theorem Sees.first {p q : P} {k : Nat} {v : Nat → W} (a : Sees M o p q k v) : o p = v 0 := by
  obtain ⟨s, t, f, ok, fs, _, n, n0, _, _, _, val, _⟩ := a
  have := val s ⟨le_refl _, M.order ok⟩
  rw [n0] at this; rw [← this, ← fs]

theorem Sees.last {p q : P} {k : Nat} {v : Nat → W} (a : Sees M o p q k v) : o q = v k := by
  obtain ⟨s, t, f, ok, _, ft, n, _, nk, _, _, val, _⟩ := a
  have := val t ⟨M.order ok, le_refl _⟩
  rw [nk] at this; rw [← this, ← ft]


/-! ### Positions -/

variable {r : P → L}

/-- The player can go from `p` to `q` while the reading stays the same all the time. -/
def Quiet (M : Motion T P) (r : P → L) (p q : P) : Prop :=
  ∃ s t f, M.Ok s t f ∧ f s = p ∧ f t = q ∧ ∀ x, In s t x → r (f x) = r p

theorem quiet_iff {p q : P} : Quiet M r p q ↔ Sees M r p q 0 fun _ => r p := by
  constructor
  · rintro ⟨s, t, f, ok, fs, ft, h⟩
    refine ⟨s, t, f, ok, fs, ft, fun _ => 0, rfl, rfl, fun _ _ _ _ _ => Nat.le_refl _, ?_,
      h, fun j hj => by omega⟩
    intro j hj; exact ⟨s, ⟨le_refl _, M.order ok⟩, by show 0 = j; omega⟩
  · rintro ⟨s, t, f, ok, fs, ft, _, _, _, _, _, val, _⟩
    exact ⟨s, t, f, ok, fs, ft, val⟩

theorem Quiet.same {p q : P} (h : Quiet M r p q) : r p = r q := (quiet_iff.1 h).last.symm

theorem Quiet.refl (M : Motion T P) (r : P → L) (p : P) : Quiet M r p p :=
  quiet_iff.2 (Sees.stay M r p)

theorem Quiet.symm {p q : P} (h : Quiet M r p q) : Quiet M r q p :=
  quiet_iff.2 ((quiet_iff.1 h).symm.congr fun _ _ => h.same)

theorem Quiet.trans {p q u : P} (h : Quiet M r p q) (h' : Quiet M r q u) : Quiet M r p u :=
  quiet_iff.2 (((quiet_iff.1 h).trans (quiet_iff.1 h')).congr fun j _ => by
    by_cases h0 : j ≤ 0 <;> simp [join, h0, h.same])

def same (M : Motion T P) (r : P → L) : Setoid P where
  r := Quiet M r
  iseqv := ⟨Quiet.refl M r, Quiet.symm, Quiet.trans⟩

/-- A position: a class of poses that can be joined without a change of reading. For solids these
are the connected components of the label regions. -/
def Pos (M : Motion T P) (r : P → L) : Type := Quotient (same M r)

/-- The position of a pose. -/
def pos (M : Motion T P) (r : P → L) (p : P) : Pos M r := Quotient.mk (same M r) p

theorem pos_eq {p q : P} : pos M r p = pos M r q ↔ Quiet M r p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem pos_onto (C : Pos M r) : ∃ p, pos M r p = C := Quotient.exists_rep C

/-- The label of a position. -/
def label : Pos M r → L := Quotient.lift r fun _ _ h => Quiet.same h

theorem label_pos (p : P) : label (pos M r p) = r p := rfl

/-- **The moves of the puzzle.** Two positions are neighbours when some motion goes from one to the
other with exactly one change of reading. -/
def Adj (C D : Pos M r) : Prop :=
  ∃ p q v, pos M r p = C ∧ pos M r q = D ∧ Sees M r p q 1 v

/-- `v 0, ..., v k` is a walk of `k` moves in the puzzle. -/
def Walk (k : Nat) (v : Nat → Pos M r) : Prop := ∀ j, j < k → Adj (v j) (v (j + 1))

/-! ### The equivalence -/

/-- If the reading changes `k` times, then the positions change `k` times, and they form a walk. -/
theorem play_is_walk {s t : T} {f : T → P} {k : Nat} {l : Nat → L} (ok : M.Ok s t f)
    (a : Shows (fun x => r (f x)) s t k l) :
    ∃ v : Nat → Pos M r, Shows (fun x => pos M r (f x)) s t k v ∧ Walk k v ∧
      ∀ j, j ≤ k → label (v j) = l j := by
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  have top : ∀ x, In s t x → n x ≤ k := fun x ix => nk ▸ mono x t ix.1 ix.2 (le_refl _)
  -- two times with the same count are joined without a change
  have block' : ∀ x y, In s t x → In s t y → n x = n y → le x y →
      Quiet M r (f x) (f y) := by
    intro x y ix iy e xy
    refine ⟨x, y, f, M.cut ok ix.1 xy iy.2, rfl, rfl, fun z iz => ?_⟩
    have iz' : In s t z := ⟨le_trans ix.1 iz.1, le_trans iz.2 iy.2⟩
    have h1 := mono x z ix.1 iz.1 iz'.2
    have h2 := mono z y iz'.1 iz.2 iy.2
    have e1 := val z iz'; have e2 := val x ix
    rw [show n z = n x by omega] at e1
    exact e1.trans e2.symm
  have block : ∀ x y, In s t x → In s t y → n x = n y → Quiet M r (f x) (f y) := by
    intro x y ix iy e
    rcases le_total x y with h | h
    · exact block' x y ix iy e h
    · exact (block' y x iy ix e.symm h).symm
  have pick : ∀ j, ∃ x, j ≤ k → In s t x ∧ n x = j := by
    intro j
    by_cases h : j ≤ k
    · obtain ⟨x, h'⟩ := onto j h; exact ⟨x, fun _ => h'⟩
    · exact ⟨s, fun h' => absurd h' h⟩
  have pick' := Classical.axiomOfChoice pick
  obtain ⟨τ, hτ⟩ := pick'
  have lab : ∀ j, j ≤ k → r (f (τ j)) = l j := by
    intro j hj
    have := val (τ j) (hτ j hj).1
    rw [(hτ j hj).2] at this; exact this
  refine ⟨fun j => pos M r (f (τ j)), ⟨n, n0, nk, mono, onto, fun x ix => ?_, fun j hj e => ?_⟩,
    fun j hj => ?_, lab⟩
  · have := hτ (n x) (top x ix)
    exact pos_eq.2 (block x _ ix this.1 this.2.symm)
  · have := (pos_eq.1 e).same
    rw [lab j (by omega), lab (j + 1) (by omega)] at this
    exact diff j hj this
  · have a := hτ j (by omega); have b := hτ (j + 1) (by omega)
    have up : le (τ j) (τ (j + 1)) := by
      rcases le_total (τ j) (τ (j + 1)) with h | h
      · exact h
      · have := mono _ _ b.1.1 h a.1.2; omega
    refine ⟨_, _, fun i => l (j + i), rfl, rfl, τ j, τ (j + 1), f, M.cut ok a.1.1 up b.1.2, rfl,
      rfl, fun x => n x - j, by show n _ - j = 0; omega, by show n _ - j = 1; omega, ?_, ?_, ?_, ?_⟩
    · intro x y sx xy yt
      have := mono x y (le_trans a.1.1 sx) xy (le_trans yt b.1.2)
      show n x - j ≤ n y - j; omega
    · intro i hi
      by_cases z : i = 0
      · exact ⟨τ j, ⟨le_refl _, up⟩, by show n _ - j = i; omega⟩
      · exact ⟨τ (j + 1), ⟨up, le_refl _⟩, by show n _ - j = i; omega⟩
    · intro x ix
      have ix' : In s t x := ⟨le_trans a.1.1 ix.1, le_trans ix.2 b.1.2⟩
      have := mono _ _ a.1.1 ix.1 ix'.2
      show r (f x) = l (j + (n x - j))
      rw [show j + (n x - j) = n x by omega]
      exact val x ix'
    · intro i hi
      have := diff (j + i) (by omega)
      exact this

theorem sees_pos {p q : P} {k : Nat} {l : Nat → L} (a : Sees M r p q k l) :
    ∃ v : Nat → Pos M r, Sees M (pos M r) p q k v ∧ Walk k v ∧ ∀ j, j ≤ k → label (v j) = l j := by
  obtain ⟨s, t, f, ok, fs, ft, sh⟩ := a
  obtain ⟨v, sv, w, lv⟩ := play_is_walk ok sh
  exact ⟨v, ⟨s, t, f, ok, fs, ft, sv⟩, w, lv⟩

theorem adj_sees {C D : Pos M r} (h : Adj C D) {p q : P} (hp : pos M r p = C)
    (hq : pos M r q = D) :
    Sees M (pos M r) p q 1 (fun j => if j = 0 then C else D) ∧ label C ≠ label D := by
  obtain ⟨p', q', l, hp', hq', see⟩ := h
  obtain ⟨v, sv, _, lv⟩ := sees_pos see
  have quiet : ∀ {a b : P}, Quiet M r a b → Sees M (pos M r) a b 0 fun _ => pos M r a := by
    intro a b h
    obtain ⟨v, sv, _, _⟩ := sees_pos (quiet_iff.1 h)
    exact sv.congr fun j hj => by rw [show j = 0 by omega, ← sv.first]
  have h1 := quiet (pos_eq.1 (hp.trans hp'.symm))
  have h2 := quiet (pos_eq.1 (hq'.trans hq.symm))
  have v0 : v 0 = C := by rw [← sv.first, hp']
  have v1 : v 1 = D := by rw [← sv.last, hq']
  refine ⟨((h1.trans sv).trans h2).congr fun j hj => ?_, ?_⟩
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · simp [join, hp]
    · simp [join, v1]
  · rw [← v0, ← v1, lv 0 (by omega), lv 1 (by omega)]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, diff⟩ := see
    exact diff 0 (by omega)

theorem walk_is_play {k : Nat} {v : Nat → Pos M r} (w : Walk k v) :
    ∀ {p q : P}, pos M r p = v 0 → pos M r q = v k → Sees M (pos M r) p q k v := by
  induction k with
  | zero =>
    intro p q hp hq
    obtain ⟨u, su, _, _⟩ := sees_pos (quiet_iff.1 (pos_eq.1 (hp.trans hq.symm)))
    exact su.congr fun j hj => by rw [show j = 0 by omega, ← su.first, hp]
  | succ k ih =>
    intro p q hp hq
    obtain ⟨m, hm⟩ := pos_onto (v k)
    have h1 := ih (fun j hj => w j (by omega)) hp hm
    have h2 := (adj_sees (w k (by omega)) hm hq).1
    refine (h1.trans h2).congr fun j hj => ?_
    unfold join
    by_cases h : j ≤ k
    · simp [h]
    · have : j = k + 1 := by omega
      subst this; simp [show ¬ k + 1 - k = 0 by omega]

theorem walk_labels {k : Nat} {v : Nat → Pos M r} (w : Walk k v) :
    ∀ j, j < k → label (v j) ≠ label (v (j + 1)) := by
  intro j hj
  obtain ⟨p, hp⟩ := pos_onto (v j); obtain ⟨q, hq⟩ := pos_onto (v (j + 1))
  exact (adj_sees (w j hj) hp hq).2

/-- Where the positions are seen, the reading is seen too. -/
theorem Sees.read {p q : P} {k : Nat} {v : Nat → Pos M r} (a : Sees M (pos M r) p q k v)
    (w : Walk k v) : Sees M r p q k fun j => label (v j) := by
  obtain ⟨s, t, f, ok, fs, ft, n, n0, nk, mono, onto, val, _⟩ := a
  exact ⟨s, t, f, ok, fs, ft, n, n0, nk, mono, onto,
    fun x ix => congrArg label (val x ix),
    walk_labels w⟩

/-- **A solid object is a puzzle.** From pose `p` to pose `q` there is a motion whose reading
changes exactly `k` times and that passes the positions `v 0, ..., v k`, exactly when these are a
walk of `k` moves from the position of `p` to the position of `q`. -/
theorem solid_is_puzzle {p q : P} {k : Nat} {v : Nat → Pos M r} :
    (∃ s t f, M.Ok s t f ∧ f s = p ∧ f t = q ∧ (∃ l, Shows (fun x => r (f x)) s t k l) ∧
      Shows (fun x => pos M r (f x)) s t k v) ↔
    Walk k v ∧ v 0 = pos M r p ∧ v k = pos M r q := by
  constructor
  · rintro ⟨s, t, f, ok, fs, ft, ⟨l, sl⟩, sv⟩
    obtain ⟨u, su, w, _⟩ := play_is_walk ok sl
    have e := (one_play su sv).2
    have see : Sees M (pos M r) p q k v := ⟨s, t, f, ok, fs, ft, sv⟩
    refine ⟨fun j hj => ?_, see.first.symm, see.last.symm⟩
    rw [← e j (by omega), ← e (j + 1) (by omega)]; exact w j hj
  · rintro ⟨w, h0, hk⟩
    obtain ⟨s, t, f, ok, fs, ft, sv⟩ := walk_is_play w h0.symm hk.symm
    obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := sv
    exact ⟨s, t, f, ok, fs, ft, ⟨fun j => label (v j), n, n0, nk, mono, onto,
      fun x ix => congrArg label (val x ix), walk_labels w⟩, n, n0, nk, mono, onto, val, diff⟩

/-- **The plays a player sees.** A list of readings can be shown with exactly `k` changes on a
motion from `p` to `q` exactly when it is the list of labels of a walk of `k` moves. -/
theorem readings_are_walks {p q : P} {k : Nat} {l : Nat → L} :
    Sees M r p q k l ↔ ∃ v : Nat → Pos M r, Walk k v ∧ v 0 = pos M r p ∧ v k = pos M r q ∧
      ∀ j, j ≤ k → label (v j) = l j := by
  constructor
  · intro a
    obtain ⟨v, sv, w, lv⟩ := sees_pos a
    exact ⟨v, w, sv.first.symm, sv.last.symm, lv⟩
  · rintro ⟨v, w, h0, hk, lv⟩
    exact ((walk_is_play w h0.symm hk.symm).read w).congr lv

/-- **Every move can be undone.** -/
theorem undo {C D : Pos M r} (h : Adj C D) : Adj D C := by
  obtain ⟨p, q, v, hp, hq, see⟩ := h
  exact ⟨q, p, _, hq, hp, see.symm⟩

/-- A move always changes the label. -/
theorem move_shows {C D : Pos M r} (h : Adj C D) : label C ≠ label D := by
  obtain ⟨p, hp⟩ := pos_onto C; obtain ⟨q, hq⟩ := pos_onto D
  exact (adj_sees h hp hq).2

/-- Every motion changes the reading only finitely often. Semialgebraic motions with semialgebraic
labels have this property. -/
def Tame (M : Motion T P) (r : P → L) : Prop :=
  ∀ s t f, M.Ok s t f → ∃ k l, Shows (fun x => r (f x)) s t k l

/-- **Every motion is exactly one play.** -/
theorem every_motion_plays (tame : Tame M r) {s t : T} {f : T → P} (ok : M.Ok s t f) :
    ∃ k, ∃ v : Nat → Pos M r, Shows (fun x => pos M r (f x)) s t k v ∧ Walk k v ∧
      ∀ k' v', Shows (fun x => pos M r (f x)) s t k' v' → k' = k ∧ ∀ j, j ≤ k → v' j = v j := by
  obtain ⟨k, l, sl⟩ := tame s t f ok
  obtain ⟨v, sv, w, _⟩ := play_is_walk ok sl
  refine ⟨k, v, sv, w, fun k' v' s' => ?_⟩
  obtain ⟨e, h⟩ := one_play sv s'
  exact ⟨e.symm, fun j hj => (h j hj).symm⟩


theorem adj_iff {p q : P} : Adj (pos M r p) (pos M r q) ↔ ∃ l, Sees M r p q 1 l := by
  constructor
  · intro h
    have a := (adj_sees h rfl rfl).1
    exact ⟨_, a.read fun j hj => by rw [show j = 0 by omega]; simpa using h⟩
  · rintro ⟨l, a⟩; exact ⟨p, q, l, rfl, rfl, a⟩

/-! ### The same puzzle in another shape -/

/-- **A change of shape that keeps the motions keeps the puzzle.** `e` carries the poses of one
object to the poses of another, one to one and onto, with the same readings, and a path is a motion
of the first exactly when its image is a motion of the second. Then the two puzzles are the same.
This is the step from a trivial family of shapes to one fixed puzzle. -/
theorem same_puzzle {P' : Type} {M' : Motion T P'} {r' : P' → L} (e : P → P') (d : P' → P)
    (ed : ∀ x, e (d x) = x) (de : ∀ x, d (e x) = x) (reading : ∀ x, r' (e x) = r x)
    (motions : ∀ s t f, M.Ok s t f ↔ M'.Ok s t fun x => e (f x)) (p q : P) :
    (pos M r p = pos M r q ↔ pos M' r' (e p) = pos M' r' (e q)) ∧
    (Adj (pos M r p) (pos M r q) ↔ Adj (pos M' r' (e p)) (pos M' r' (e q))) ∧
    label (pos M' r' (e p)) = label (pos M r p) := by
  have see : ∀ k l, Sees M r p q k l ↔ Sees M' r' (e p) (e q) k l := by
    intro k l
    constructor
    · rintro ⟨s, t, f, ok, fs, ft, sh⟩
      exact ⟨s, t, _, (motions s t f).1 ok, by simp only [fs], by simp only [ft],
        sh.congr (fun x _ => (reading _).symm) fun _ _ => rfl⟩
    · rintro ⟨s, t, f, ok, fs, ft, sh⟩
      have back : (fun x => e (d (f x))) = f := funext fun x => ed _
      refine ⟨s, t, fun x => d (f x), (motions s t _).2 (by rw [back]; exact ok),
        by show d _ = p; rw [fs, de], by show d _ = q; rw [ft, de],
        sh.congr (fun x _ => by rw [← reading, ed]) fun _ _ => rfl⟩
  refine ⟨?_, ?_, reading p⟩
  · rw [pos_eq, pos_eq, quiet_iff, quiet_iff, see, reading]
  · rw [adj_iff, adj_iff]
    exact ⟨fun ⟨l, h⟩ => ⟨l, (see 1 l).1 h⟩, fun ⟨l, h⟩ => ⟨l, (see 1 l).2 h⟩⟩

/-- The motions that stay inside a set `F` of legal poses. -/
def Motion.inside (M : Motion T P) (F : P → Prop) : Motion T { p // F p } where
  Ok s t f := M.Ok s t fun x => (f x).1
  order h := M.order h
  rest p h := M.rest p.1 h
  cut h := M.cut h
  glue {s m t f g} h h' e := by
    have := M.glue h h' (congrArg Subtype.val e)
    have same : (fun x => (if le x m then f x else g x).1) =
        fun x => if le x m then (f x).1 else (g x).1 := by funext x; split <;> rfl
    show M.Ok s t fun x => (if le x m then f x else g x).1
    rw [same]; exact this
  shift c h := M.shift c h
  back h := M.back h

/-- **Between two shapes.** Let the legal poses `F` of a real object lie between the legal poses
`A` of a tighter object and `B` of a looser one. If the tight and the loose object have the same
plays from the start pose, then the real object has these plays too, and no others. -/
theorem between {A F B : P → Prop} (af : ∀ x, A x → F x) (fb : ∀ x, F x → B x) (r : P → L)
    {p : P} (hp : A p)
    (agree : ∀ k l, (∃ q, Sees (M.inside B) (fun x => r x.1) ⟨p, fb p (af p hp)⟩ q k l) →
      ∃ q, Sees (M.inside A) (fun x => r x.1) ⟨p, hp⟩ q k l) (k : Nat) (l : Nat → L) :
    (∃ q, Sees (M.inside F) (fun x => r x.1) ⟨p, af p hp⟩ q k l) ↔
      ∃ q, Sees (M.inside A) (fun x => r x.1) ⟨p, hp⟩ q k l := by
  have widen : ∀ {C D : P → Prop} (cd : ∀ x, C x → D x) {a b : { x // C x }},
      Sees (M.inside C) (fun x => r x.1) a b k l →
      Sees (M.inside D) (fun x => r x.1) ⟨a.1, cd _ a.2⟩ ⟨b.1, cd _ b.2⟩ k l := by
    rintro C D cd a b ⟨s, t, f, ok, fs, ft, sh⟩
    exact ⟨s, t, fun x => ⟨(f x).1, cd _ (f x).2⟩, ok, by simp only [fs], by simp only [ft], sh⟩
  exact ⟨fun ⟨q, h⟩ => agree k l ⟨_, widen fb h⟩, fun ⟨q, h⟩ => ⟨_, widen af h⟩⟩

/-! ### The converse -/

/-- Walking on a graph, one step for each unit of time. -/
def steps {V : Type} (G : V → V → Prop) (symm : ∀ {a b}, G a b → G b a) : Motion Int V where
  Ok s t f := s ≤ t ∧ ∀ i, s ≤ i → i < t → f i = f (i + 1) ∨ G (f i) (f (i + 1))
  order h := h.1
  rest _ h := ⟨h, fun _ _ _ => Or.inl rfl⟩
  cut {s t f s' t'} h a b c := ⟨b, fun i hi hj => h.2 i (Int.le_trans a hi) (Int.lt_of_lt_of_le hj c)⟩
  glue {s m t f g} h h' e := by
    refine ⟨Int.le_trans h.1 h'.1, fun i hi hj => ?_⟩
    by_cases a : i + 1 ≤ m
    · have a' : le (i + 1) m := a
      have b' : le i m := show i ≤ m by omega
      simp only [a', b', if_true]; exact h.2 i hi (by omega)
    · have a' : ¬ le (i + 1) m := a
      by_cases b : i ≤ m
      · have : i = m := by omega
        subst this
        simp only [a', le_refl, if_true, if_false, e]; exact h'.2 i (Int.le_refl _) hj
      · have b' : ¬ le i m := b
        simp only [a', b', if_false]; exact h'.2 i (by omega) hj
  shift {s t f} c h := by
    refine ⟨Int.add_le_add_right h.1 c, fun i hi hj => ?_⟩
    have hi' : s + c ≤ i := hi
    have hj' : i < t + c := hj
    show f (i + -c) = f (i + 1 + -c) ∨ G (f (i + -c)) (f (i + 1 + -c))
    rw [show i + 1 + -c = i + -c + 1 by omega]
    exact h.2 _ (by omega) (by omega)
  back {s t f} h := by
    refine ⟨Int.neg_le_neg h.1, fun i hi hj => ?_⟩
    have hi' : -t ≤ i := hi
    have hj' : i < -s := hj
    show f (-i) = f (-(i + 1)) ∨ G (f (-i)) (f (-(i + 1)))
    have := h.2 (-(i + 1)) (by omega) (by omega)
    rw [show -(i + 1) + 1 = -i by omega] at this
    exact this.imp Eq.symm symm

section Converse
variable {V : Type} {G : V → V → Prop} {symm : ∀ {a b}, G a b → G b a} {lab : V → L}

theorem span {s t : Int} (h : s ≤ t) : ∃ d : Nat, t = s + d :=
  ⟨(t - s).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩

theorem one_step (lab : V → L) {f : Int → V}
    {m : Int} (h : f m = f (m + 1) ∨ lab (f m) ≠ lab (f (m + 1))) :
    ∃ k l, Shows (fun x => lab (f x)) m (m + 1) k l := by
  have two : ∀ x : Int, In m (m + 1) x → x = m ∨ x = m + 1 := by
    intro x ix
    have h1 : m ≤ x := ix.1
    have h2 : x ≤ m + 1 := ix.2
    omega
  have ends : In m (m + 1) m ∧ In m (m + 1) (m + 1) :=
    ⟨⟨Int.le_refl _, show m ≤ m + 1 by omega⟩, ⟨show m ≤ m + 1 by omega, Int.le_refl _⟩⟩
  by_cases e : lab (f m) = lab (f (m + 1))
  · refine ⟨0, fun _ => lab (f m), fun _ => 0, rfl, rfl, fun _ _ _ _ _ => Nat.le_refl _,
      fun j hj => ⟨m, ends.1, by show 0 = j; omega⟩, fun x ix => ?_, fun j hj => by omega⟩
    rcases two x ix with rfl | rfl
    · rfl
    · exact e.symm
  · refine ⟨1, fun j => if j = 0 then lab (f m) else lab (f (m + 1)),
      fun x => if x ≤ m then 0 else 1, by simp, by simp [show ¬ m + 1 ≤ m by omega], ?_, ?_, ?_, ?_⟩
    · intro x y _ xy _
      have xy' : x ≤ y := xy
      by_cases hy : y ≤ m
      · simp [hy, show x ≤ m by omega]
      · by_cases hx : x ≤ m <;> simp [hy, hx]
    · intro j hj
      by_cases z : j = 0
      · exact ⟨m, ends.1, by simp [z]⟩
      · exact ⟨m + 1, ends.2, by simp [show ¬ m + 1 ≤ m by omega]; omega⟩
    · intro x ix
      rcases two x ix with rfl | rfl
      · simp
      · simp [show ¬ m + 1 ≤ m by omega]
    · intro j hj
      have : j = 0 := by omega
      subst this; simpa using e

/-- **The converse.** Every graph whose moves can be undone, with any labels that change along
every move, is the puzzle of a family of motions: each vertex is one position with its label, and
the neighbours are the same. Every motion of this family changes the reading finitely often. -/
theorem every_graph_is_one (proper : ∀ {a b}, G a b → lab a ≠ lab b) :
    (∀ a b, pos (steps G symm) lab a = pos (steps G symm) lab b ↔ a = b) ∧
    (∀ C : Pos (steps G symm) lab, ∃ a, pos (steps G symm) lab a = C) ∧
    (∀ a b, Adj (pos (steps G symm) lab a) (pos (steps G symm) lab b) ↔ G a b) ∧
    (∀ a, label (pos (steps G symm) lab a) = lab a) ∧
    Tame (steps G symm) lab := by
  have fixed : ∀ {s t : Int} {f : Int → V}, (steps G symm).Ok s t f →
      ∀ d : Nat, ∀ x : Int, x = s + d → x ≤ t →
      (∀ y, s ≤ y → y ≤ x → lab (f y) = lab (f s)) → f x = f s := by
    intro s t f ok d
    induction d with
    | zero => intro x hx _ _; rw [hx]; simp
    | succ d ih =>
      intro x hx xt h
      have h1 := ih (s + d) rfl (by omega) fun y a b => h y a (by omega)
      have h2 := ok.2 (s + d) (by omega) (by omega)
      rw [show s + (d : Int) + 1 = x by omega] at h2
      rcases h2 with h2 | h2
      · rw [← h2, h1]
      · have := proper h2
        rw [h (s + d) (by omega) (by omega), h x (by omega) (by omega)] at this
        exact absurd rfl this
  refine ⟨fun a b => ⟨fun h => ?_, fun h => by rw [h]⟩, pos_onto, fun a b => ⟨fun h => ?_, fun h => ?_⟩,
    fun _ => rfl, ?_⟩
  · obtain ⟨s, t, f, ok, fs, ft, h⟩ := pos_eq.1 h
    have st := ok.1
    obtain ⟨d, hd⟩ := span st
    have := fixed ok d t hd (Int.le_refl _) fun y h1 h2 => by
      rw [h y ⟨h1, h2⟩, fs]
    rw [← fs, ← ft, this]
  · obtain ⟨l, s, t, f, ok, fs, ft, n, n0, nk, mono, _, val, diff⟩ := adj_iff.1 h
    have st := ok.1
    have mono : ∀ x y : Int, s ≤ x → x ≤ y → y ≤ t → n x ≤ n y := mono
    have val : ∀ x : Int, s ≤ x → x ≤ t → lab (f x) = l (n x) := fun x a b => val x ⟨a, b⟩
    have go : ∀ d : Nat, s + d ≤ t → n (s + d) = 0 ∨ G a b := by
      intro d
      induction d with
      | zero => intro _; left; simpa using n0
      | succ d ih =>
        intro hd
        rcases ih (by omega) with h | h
        · have top := mono (s + (d + 1 : Nat)) t (by omega) hd (Int.le_refl _)
          by_cases z : n (s + (d + 1 : Nat)) = 0
          · exact Or.inl z
          · right
            have one : n (s + (d + 1 : Nat)) = 1 := by omega
            have left := fixed ok d (s + d) rfl (by omega) fun y h1 h2 => by
              have := mono y (s + d) h1 h2 (by omega)
              rw [val y h1 (by omega), val s (Int.le_refl _) st, n0, show n y = 0 by omega]
            obtain ⟨d', hd'⟩ := span hd
            have right := fixed ((steps G symm).cut ok (show s ≤ s + (d + 1 : Nat) by omega) hd
              (Int.le_refl _)) d' t hd' (Int.le_refl _)
              fun y h1 h2 => by
                have h3 := mono _ y (by omega) h1 h2
                have h4 := mono y t (by omega) h2 (Int.le_refl _)
                rw [val y (by omega) h2, val _ (by omega) hd, one, show n y = 1 by omega]
            have step := ok.2 (s + d) (by omega) (by omega)
            rw [show s + (d : Int) + 1 = s + (d + 1 : Nat) by omega, left, ← right, fs, ft] at step
            rcases step with e | g
            · have e0 := val s (Int.le_refl _) st
              have e1 := val t st (Int.le_refl _)
              rw [n0, fs, e] at e0; rw [nk, ft] at e1
              exact absurd (e0.symm.trans e1) (diff 0 (by omega))
            · exact g
        · exact Or.inr h
    obtain ⟨d, hd⟩ := span st
    rcases go d (by omega) with h | h
    · rw [← hd, nk] at h; omega
    · exact h
  · let f : Int → V := fun i => if i ≤ 0 then a else b
    have ok : (steps G symm).Ok 0 (0 + 1) f := by
      refine ⟨by omega, fun i hi hj => ?_⟩
      have : i = 0 := by omega
      subst this; right; simpa [f] using h
    obtain ⟨k, l, sh⟩ := one_step lab (f := f) (m := 0) (Or.inr (by simpa [f] using proper h))
    have f0 : f 0 = a := by simp [f]
    have f1 : f (0 + 1) = b := by simp [f]
    have see : Sees (steps G symm) lab a b k l := ⟨0, 0 + 1, f, ok, f0, f1, sh⟩
    have hk : k = 1 := by
      obtain ⟨n, n0, nk, _, onto, val, _⟩ := sh
      have h1 : k ≠ 0 := by
        intro z
        have := val (0 : Int) ⟨Int.le_refl _, show (0 : Int) ≤ 0 + 1 by omega⟩
        have h2 := val (0 + 1 : Int) ⟨show (0 : Int) ≤ 0 + 1 by omega, Int.le_refl _⟩
        rw [n0] at this; rw [nk, z] at h2
        simp only [f0] at this; simp only [f1] at h2
        exact proper h (this.trans h2.symm)
      have h2 : ¬ 2 ≤ k := by
        intro z
        obtain ⟨x, ix, nx⟩ := onto 1 (by omega)
        have a1 : (0 : Int) ≤ x := ix.1
        have a2 : x ≤ 0 + 1 := ix.2
        rcases (show x = 0 ∨ x = 0 + 1 by omega) with rfl | rfl
        · rw [n0] at nx; omega
        · rw [nk] at nx; omega
      omega
    subst hk
    exact adj_iff.2 ⟨l, see⟩
  · intro s t f ok
    have st := ok.1
    have go : ∀ d : Nat, s + d ≤ t → ∃ k l, Shows (fun x => lab (f x)) s (s + d) k l := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨0, fun _ => lab (f s), fun _ => 0, rfl, rfl, fun _ _ _ _ _ => Nat.le_refl _,
          fun j hj => ⟨s, ⟨Int.le_refl _, show s ≤ s + (0 : Nat) by omega⟩, by show 0 = j; omega⟩,
          fun x ix => ?_, fun j hj => by omega⟩
        have h1 : s ≤ x := ix.1
        have h2 : x ≤ s + (0 : Nat) := ix.2
        show lab (f x) = lab (f s)
        rw [show x = s by omega]
      | succ d ih =>
        intro hd
        obtain ⟨k, l, sh⟩ := ih (by omega)
        obtain ⟨k', l', sh'⟩ := one_step lab (f := f) (m := s + d)
          ((ok.2 (s + d) (by omega) (by omega)).imp id proper)
        have := Shows.glue (show s ≤ s + d by omega) (show s + (d : Int) ≤ s + d + 1 by omega)
          sh sh' rfl
        refine ⟨_, _, (show s + ((d + 1 : Nat) : Int) = s + d + 1 by omega) ▸
          this.congr (fun x _ => by split <;> rfl) fun _ _ => rfl⟩
    obtain ⟨d, hd⟩ := span st
    have := go d (by omega)
    rwa [← hd] at this

end Converse


/-! ### Two objects side by side -/

/-- The reading changes once between `p` and `q`, and the old reading has a last moment `c`. For
solids: the region of `p` contains a point of the closure of the region of `q`. -/
def Leaves (M : Motion T P) (r : P → L) (p q : P) : Prop :=
  ∃ s c t f, M.Ok s t f ∧ f s = p ∧ f t = q ∧ le s c ∧ le c t ∧
    (∀ x, le s x → le x c → r (f x) = r p) ∧
    (∀ x, le x t → ¬ le x c → r (f x) = r q) ∧ r p ≠ r q

/-- An arrow from position `C` to position `D`. -/
def Arrow (C D : Pos M r) : Prop := ∃ p q, pos M r p = C ∧ pos M r q = D ∧ Leaves M r p q

/-- Every cut of time has a last moment before it or a first moment after it. The real numbers
have this property, and so do the whole numbers. -/
def Sharp (T : Type) [Clock T] : Prop :=
  ∀ (S : T → Prop) (a b : T), S a → ¬ S b → (∀ x y, le x y → S y → S x) →
    ∃ c, (∀ x, S x ↔ le x c) ∨ (∀ x, S x ↔ ¬ le c x)

theorem sharp_int : Sharp Int := by
  intro S a b sa sb low
  have low : ∀ x y : Int, x ≤ y → S y → S x := low
  have ab : a ≤ b := by
    rcases Int.le_total a b with h | h
    · exact h
    · exact absurd (low b a h sa) sb
  obtain ⟨d, hd⟩ := span ab
  have go : ∀ d : Nat, ¬ S (a + d) → ∃ c : Int, S c ∧ ¬ S (c + 1) := by
    intro d
    induction d with
    | zero => intro h; exact absurd (by simpa using sa) h
    | succ d ih =>
      intro h
      by_cases e : S (a + d)
      · exact ⟨a + d, e, by rwa [show a + (d : Int) + 1 = a + (d + 1 : Nat) by omega]⟩
      · exact ih e
  obtain ⟨c, sc, nc⟩ := go d (by rwa [← hd])
  refine ⟨c, Or.inl fun x => ⟨fun h => ?_, fun h => low x c h sc⟩⟩
  show x ≤ c
  by_cases h' : x ≤ c
  · exact h'
  · exact absurd (low (c + 1) x (by omega) h) nc

/-- A change of reading at a sharp moment is one change. -/
theorem shows_one {f : T → W} {s c t : T} {a b : W} (sc : le s c) (tc : ¬ le t c)
    (ha : ∀ x, le s x → le x c → f x = a) (hb : ∀ x, le x t → ¬ le x c → f x = b) (ab : a ≠ b) :
    Shows f s t 1 fun j => if j = 0 then a else b := by
  have ct : le c t := (le_total t c).resolve_left tc
  refine ⟨fun x => if le x c then 0 else 1, by simp [sc], by simp [tc], ?_, ?_, ?_, ?_⟩
  · intro x y _ xy _
    by_cases hy : le y c
    · simp [hy, le_trans xy hy]
    · by_cases hx : le x c <;> simp [hx, hy]
  · intro j hj
    by_cases z : j = 0
    · exact ⟨s, ⟨le_refl _, le_trans sc ct⟩, by simp [sc, z]⟩
    · exact ⟨t, ⟨le_trans sc ct, le_refl _⟩, by simp [tc]; omega⟩
  · intro x ix
    by_cases hx : le x c
    · simp [hx, ha x ix.1 hx]
    · simp [hx, hb x ix.2 hx]
  · intro j hj
    have : j = 0 := by omega
    subst this; simpa using ab

theorem Leaves.not_end {s c t : T} {f : T → P} {p q : P} (ft : f t = q) (ct : le c t)
    (sc : le s c) (h : ∀ x, le s x → le x c → r (f x) = r p) (d : r p ≠ r q) : ¬ le t c := by
  intro tc
  have := h t (le_trans sc ct) tc
  rw [ft] at this; exact d this.symm

theorem Leaves.adj {p q : P} (h : Leaves M r p q) : Adj (pos M r p) (pos M r q) := by
  obtain ⟨s, c, t, f, ok, fs, ft, sc, ct, h0, h1, d⟩ := h
  exact adj_iff.2 ⟨_, s, t, f, ok, fs, ft,
    shows_one sc (Leaves.not_end ft ct sc h0 d) h0 h1 d⟩

/-- Both objects move at the same time, each in its own way. -/
def both {P₁ P₂ : Type} (M₁ : Motion T P₁) (M₂ : Motion T P₂) : Motion T (P₁ × P₂) where
  Ok s t f := M₁.Ok s t (fun x => (f x).1) ∧ M₂.Ok s t fun x => (f x).2
  order h := M₁.order h.1
  rest p h := ⟨M₁.rest p.1 h, M₂.rest p.2 h⟩
  cut h a b c := ⟨M₁.cut h.1 a b c, M₂.cut h.2 a b c⟩
  glue {s m t f g} h h' e := by
    have a := M₁.glue h.1 h'.1 (congrArg Prod.fst e)
    have b := M₂.glue h.2 h'.2 (congrArg Prod.snd e)
    have ea : (fun x => (if le x m then f x else g x).1) =
        fun x => if le x m then (f x).1 else (g x).1 := by funext x; split <;> rfl
    have eb : (fun x => (if le x m then f x else g x).2) =
        fun x => if le x m then (f x).2 else (g x).2 := by funext x; split <;> rfl
    show M₁.Ok s t (fun x => (if le x m then f x else g x).1) ∧
      M₂.Ok s t fun x => (if le x m then f x else g x).2
    rw [ea, eb]; exact ⟨a, b⟩
  shift c h := ⟨M₁.shift c h.1, M₂.shift c h.2⟩
  back h := ⟨M₁.back h.1, M₂.back h.2⟩

/-- Both readings together. -/
def pair {P₁ P₂ L₁ L₂ : Type} (r₁ : P₁ → L₁) (r₂ : P₂ → L₂) : P₁ × P₂ → L₁ × L₂ :=
  fun p => (r₁ p.1, r₂ p.2)

section Product
variable {P₁ P₂ L₁ L₂ : Type} {M₁ : Motion T P₁} {M₂ : Motion T P₂} {r₁ : P₁ → L₁} {r₂ : P₂ → L₂}

theorem quiet_both {p q : P₁ × P₂} :
    Quiet (both M₁ M₂) (pair r₁ r₂) p q ↔ Quiet M₁ r₁ p.1 q.1 ∧ Quiet M₂ r₂ p.2 q.2 := by
  constructor
  · rintro ⟨s, t, f, ok, fs, ft, h⟩
    exact ⟨⟨s, t, _, ok.1, by simp only [fs], by simp only [ft], fun x ix => congrArg Prod.fst (h x ix)⟩,
      ⟨s, t, _, ok.2, by simp only [fs], by simp only [ft], fun x ix => congrArg Prod.snd (h x ix)⟩⟩
  · rintro ⟨⟨s, t, f, ok, fs, ft, h⟩, ⟨s', t', f', ok', fs', ft', h'⟩⟩
    have a : Quiet (both M₁ M₂) (pair r₁ r₂) (p.1, p.2) (q.1, p.2) :=
      ⟨s, t, fun x => (f x, p.2), ⟨ok, M₂.rest _ (M₁.order ok)⟩, by simp only [fs], by simp only [ft],
        fun x ix => by show (r₁ (f x), r₂ p.2) = _; rw [h x ix]; rfl⟩
    have b : Quiet (both M₁ M₂) (pair r₁ r₂) (q.1, p.2) (q.1, q.2) :=
      ⟨s', t', fun x => (q.1, f' x), ⟨M₁.rest _ (M₂.order ok'), ok'⟩, by simp only [fs'], by simp only [ft'],
        fun x ix => by show (r₁ q.1, r₂ (f' x)) = _; rw [h' x ix]; rfl⟩
    exact a.trans b

/-- A position of the pair is a pair of positions. -/
theorem pos_both {p q : P₁ × P₂} :
    pos (both M₁ M₂) (pair r₁ r₂) p = pos (both M₁ M₂) (pair r₁ r₂) q ↔
      pos M₁ r₁ p.1 = pos M₁ r₁ q.1 ∧ pos M₂ r₂ p.2 = pos M₂ r₂ q.2 := by
  rw [pos_eq, pos_eq, pos_eq, quiet_both]

theorem both_eq {p₁ q₁ : P₁} {p₂ q₂ : P₂} (h : pos M₁ r₁ p₁ = pos M₁ r₁ q₁)
    (h' : pos M₂ r₂ p₂ = pos M₂ r₂ q₂) : pos (both M₁ M₂) (pair r₁ r₂) (p₁, p₂) =
      pos (both M₁ M₂) (pair r₁ r₂) (q₁, q₂) := pos_both.2 ⟨h, h'⟩

theorem together {p₁ q₁ : P₁} {p₂ q₂ : P₂} (a : Leaves M₁ r₁ p₁ q₁) (b : Leaves M₂ r₂ p₂ q₂) :
    Adj (pos (both M₁ M₂) (pair r₁ r₂) (p₁, p₂)) (pos (both M₁ M₂) (pair r₁ r₂) (q₁, q₂)) := by
  obtain ⟨s, c, t, f, ok, fs, ft, sc, ct, h0, h1, d⟩ := a
  obtain ⟨s', c', t', f', ok', fs', ft', sc', ct', h0', h1', d'⟩ := b
  have tc := Leaves.not_end ft ct sc h0 d
  have tc' := Leaves.not_end ft' ct' sc' h0' d'
  -- move the second motion in time until the two moments agree
  let e := sub c c'
  have ce : add c' e = c := by show add c' (sub c c') = c; rw [add_comm, add_sub]
  have ok2 := M₂.shift e ok'
  let g : T → P₂ := fun x => f' (sub x e)
  have back : ∀ {x y : T}, le x (add y e) → le (sub x e) y := fun {x y} h => by
    have := sub_le e h; rwa [sub_add] at this
  have forth : ∀ {x y : T}, le (add y e) x → le y (sub x e) := fun {x y} h => by
    have := sub_le e h; rwa [sub_add] at this
  have g0 : ∀ x, le (add s' e) x → le x c → r₂ (g x) = r₂ p₂ := fun x h h' =>
    h0' _ (forth h) (back (by rwa [ce]))
  have g1 : ∀ x, le x (add t' e) → ¬ le x c → r₂ (g x) = r₂ q₂ := fun x h h' =>
    h1' _ (back h) fun h'' => h' (by
      have := add_le e h''; rwa [add_sub, ce] at this)
  have sc2 : le (add s' e) c := by have := add_le e sc'; rwa [ce] at this
  have ct2 : le c (add t' e) := by have := add_le e ct'; rwa [ce] at this
  have tc2 : ¬ le (add t' e) c := fun h => tc' (by
    have := sub_le e h; rwa [sub_add, show sub c e = c' by
      have h3 := sub_add c' e; rwa [ce] at h3] at this)
  have gs : g (add s' e) = p₂ := by show f' (sub (add s' e) e) = p₂; rw [sub_add, fs']
  have gt : g (add t' e) = q₂ := by show f' (sub (add t' e) e) = q₂; rw [sub_add, ft']
  -- the later start and the earlier end
  have start : ∃ u, le s u ∧ le (add s' e) u ∧ le u c := by
    rcases le_total s (add s' e) with h | h
    · exact ⟨_, h, le_refl _, sc2⟩
    · exact ⟨_, le_refl _, h, sc⟩
  have stop : ∃ w, le w t ∧ le w (add t' e) ∧ ¬ le w c := by
    rcases le_total t (add t' e) with h | h
    · exact ⟨_, le_refl _, h, tc⟩
    · exact ⟨_, h, le_refl _, tc2⟩
  obtain ⟨u, su, su', uc⟩ := start
  obtain ⟨w, wt, wt', wc⟩ := stop
  have cw : le c w := (le_total w c).resolve_left wc
  have q1 : pos M₁ r₁ p₁ = pos M₁ r₁ (f u) := pos_eq.2 ⟨s, u, f,
    M₁.cut ok (le_refl _) su (le_trans uc ct), fs, rfl, fun x ix => h0 x ix.1 (le_trans ix.2 uc)⟩
  have q2 : pos M₂ r₂ p₂ = pos M₂ r₂ (g u) := pos_eq.2 ⟨_, u, g,
    M₂.cut ok2 (le_refl _) su' (le_trans uc ct2), gs, rfl,
    fun x ix => g0 x ix.1 (le_trans ix.2 uc)⟩
  have past : ∀ {x}, le w x → ¬ le x c := fun h h' => wc (le_trans h h')
  have q3 : pos M₁ r₁ (f w) = pos M₁ r₁ q₁ := pos_eq.2 ⟨w, t, f,
    M₁.cut ok (le_trans sc cw) wt (le_refl _), rfl, ft, fun x ix => by
      rw [h1 x ix.2 (past ix.1), h1 w wt wc]⟩
  have q4 : pos M₂ r₂ (g w) = pos M₂ r₂ q₂ := pos_eq.2 ⟨w, _, g,
    M₂.cut ok2 (le_trans sc2 cw) wt' (le_refl _), rfl, gt, fun x ix => by
      rw [g1 x ix.2 (past ix.1), g1 w wt' wc]⟩
  have key : Leaves (both M₁ M₂) (pair r₁ r₂) (f u, g u) (f w, g w) := by
    refine ⟨u, c, w, fun x => (f x, g x), ⟨M₁.cut ok su (le_trans uc cw) wt,
      M₂.cut ok2 su' (le_trans uc cw) wt'⟩, rfl, rfl, uc, cw, fun x a b => ?_, fun x a b => ?_, ?_⟩
    · show (r₁ (f x), r₂ (g x)) = (r₁ (f u), r₂ (g u))
      rw [h0 x (le_trans su a) b, h0 u su uc, g0 x (le_trans su' a) b, g0 u su' uc]
    · show (r₁ (f x), r₂ (g x)) = (r₁ (f w), r₂ (g w))
      rw [h1 x (le_trans a wt) b, h1 w wt wc, g1 x (le_trans a wt') b, g1 w wt' wc]
    · intro h
      have := congrArg Prod.fst h
      simp only [pair] at this
      rw [h0 u su uc, h1 w wt wc] at this; exact d this
  have := key.adj
  rwa [both_eq q1.symm q2.symm, both_eq q3 q4] at this

/-- **Two objects side by side.** One move of the pair is a move of the first, a move of the
second, or a move of both at the same moment. The last is possible exactly when the two moves have
arrows in the same direction. -/
theorem moves_both (sharp : Sharp T) {p₁ q₁ : P₁} {p₂ q₂ : P₂} :
    Adj (pos (both M₁ M₂) (pair r₁ r₂) (p₁, p₂)) (pos (both M₁ M₂) (pair r₁ r₂) (q₁, q₂)) ↔
      (Adj (pos M₁ r₁ p₁) (pos M₁ r₁ q₁) ∧ pos M₂ r₂ p₂ = pos M₂ r₂ q₂) ∨
      (pos M₁ r₁ p₁ = pos M₁ r₁ q₁ ∧ Adj (pos M₂ r₂ p₂) (pos M₂ r₂ q₂)) ∨
      (Arrow (pos M₁ r₁ p₁) (pos M₁ r₁ q₁) ∧ Arrow (pos M₂ r₂ p₂) (pos M₂ r₂ q₂)) ∨
      (Arrow (pos M₁ r₁ q₁) (pos M₁ r₁ p₁) ∧ Arrow (pos M₂ r₂ q₂) (pos M₂ r₂ p₂)) := by
  constructor
  · intro h
    obtain ⟨l, s, t, f, ok, fs, ft, n, n0, nk, mono, onto, val, diff⟩ := adj_iff.1 h
    have st := (both M₁ M₂).order ok
    have top : ∀ x, In s t x → n x ≤ 1 := fun x ix => nk ▸ mono x t ix.1 ix.2 (le_refl _)
    have is : In s t s := ⟨le_refl _, st⟩
    have it : In s t t := ⟨st, le_refl _⟩
    have e0 : pair r₁ r₂ (p₁, p₂) = l 0 := by have := val s is; rw [n0] at this; rw [← fs]; exact this
    have e1 : pair r₁ r₂ (q₁, q₂) = l 1 := by have := val t it; rw [nk] at this; rw [← ft]; exact this
    have v1 : ∀ x, In s t x → r₁ (f x).1 = (l (n x)).1 := fun x ix => congrArg Prod.fst (val x ix)
    have v2 : ∀ x, In s t x → r₂ (f x).2 = (l (n x)).2 := fun x ix => congrArg Prod.snd (val x ix)
    have a0 : r₁ p₁ = (l 0).1 := congrArg Prod.fst e0
    have b0 : r₂ p₂ = (l 0).2 := congrArg Prod.snd e0
    have a1 : r₁ q₁ = (l 1).1 := congrArg Prod.fst e1
    have b1 : r₂ q₂ = (l 1).2 := congrArg Prod.snd e1
    have zero_one : ∀ x, In s t x → n x = 0 ∨ n x = 1 := fun x ix => by have := top x ix; omega
    by_cases h1 : (l 0).1 = (l 1).1
    · right; left
      have h2 : (l 0).2 ≠ (l 1).2 := fun h2 => diff 0 (by omega) (Prod.ext h1 h2)
      refine ⟨pos_eq.2 ⟨s, t, _, ok.1, by simp only [fs], by simp only [ft], fun x ix => ?_⟩,
        adj_iff.2 ⟨fun j => (l j).2, s, t, _, ok.2, by simp only [fs], by simp only [ft], n, n0, nk, mono, onto,
          v2, fun j hj => by rw [show j = 0 by omega]; exact h2⟩⟩
      show r₁ (f x).1 = r₁ p₁
      rw [v1 x ix, a0]
      rcases zero_one x ix with z | z <;> rw [z]; exact h1.symm
    · by_cases h2 : (l 0).2 = (l 1).2
      · left
        refine ⟨adj_iff.2 ⟨fun j => (l j).1, s, t, _, ok.1, by simp only [fs], by simp only [ft], n, n0, nk,
          mono, onto, v1, fun j hj => by rw [show j = 0 by omega]; exact h1⟩,
          pos_eq.2 ⟨s, t, _, ok.2, by simp only [fs], by simp only [ft], fun x ix => ?_⟩⟩
        show r₂ (f x).2 = r₂ p₂
        rw [v2 x ix, b0]
        rcases zero_one x ix with z | z <;> rw [z]; exact h2.symm
      · right; right
        -- the last moment of the old reading, or the first moment of the new one
        obtain ⟨c, hc⟩ := sharp (fun x => le x s ∨ (le x t ∧ n x = 0)) s t (Or.inl (le_refl _))
          (by
            rintro (h | h)
            · have := le_antisymm h st; rw [← this, nk] at n0; omega
            · rw [nk] at h; omega)
          (by
            intro x y xy hy
            rcases hy with hy | ⟨hy, z⟩
            · exact Or.inl (le_trans xy hy)
            · rcases le_total x s with h | h
              · exact Or.inl h
              · exact Or.inr ⟨le_trans xy hy, by have := mono x y h xy hy; omega⟩)
        have inside : ∀ x, In s t x → ((le x s ∨ (le x t ∧ n x = 0)) ↔ n x = 0) := by
          intro x ix
          constructor
          · rintro (h | h)
            · rw [le_antisymm h ix.1, n0]
            · exact h.2
          · exact fun h => Or.inr ⟨ix.2, h⟩
        rcases hc with hc | hc
        · left
          have sc : le s c := (hc s).1 (Or.inl (le_refl _))
          have tc : ¬ le t c := fun h => by
            have := (inside t it).1 ((hc t).2 h); omega
          have ct : le c t := (le_total t c).resolve_left tc
          have old : ∀ x, le s x → le x c → n x = 0 := fun x a b =>
            (inside x ⟨a, le_trans b ct⟩).1 ((hc x).2 b)
          have new : ∀ x, le x t → ¬ le x c → n x = 1 := fun x a b => by
            have ix : In s t x := ⟨le_trans sc ((le_total x c).resolve_left b), a⟩
            rcases zero_one x ix with z | z
            · exact absurd ((hc x).1 ((inside x ix).2 z)) b
            · exact z
          have inn : ∀ x, le x t → ¬ le x c → In s t x := fun x a b =>
            ⟨le_trans sc ((le_total x c).resolve_left b), a⟩
          exact ⟨⟨_, _, rfl, rfl, s, c, t, _, ok.1, by simp only [fs], by simp only [ft], sc, ct,
              fun x a b => by rw [v1 x ⟨a, le_trans b ct⟩, old x a b, a0],
              fun x a b => by rw [v1 x (inn x a b), new x a b, a1], by rw [a0, a1]; exact h1⟩,
            ⟨_, _, rfl, rfl, s, c, t, _, ok.2, by simp only [fs], by simp only [ft], sc, ct,
              fun x a b => by rw [v2 x ⟨a, le_trans b ct⟩, old x a b, b0],
              fun x a b => by rw [v2 x (inn x a b), new x a b, b1], by rw [b0, b1]; exact h2⟩⟩
        · right
          have sc : ¬ le c s := (hc s).1 (Or.inl (le_refl _))
          have sc' : le s c := (le_total c s).resolve_left sc
          have ct : le c t := by
            by_cases h : le c t
            · exact h
            · have := (inside t it).1 ((hc t).2 h); omega
          have new : ∀ x, le c x → le x t → n x = 1 := fun x a b => by
            have ix : In s t x := ⟨le_trans sc' a, b⟩
            rcases zero_one x ix with z | z
            · exact absurd a ((hc x).1 ((inside x ix).2 z))
            · exact z
          have old : ∀ x, le s x → ¬ le c x → In s t x ∧ n x = 0 := fun x a b => by
            have ix : In s t x := ⟨a, le_trans ((le_total c x).resolve_left b) ct⟩
            exact ⟨ix, (inside x ix).1 ((hc x).2 b)⟩
          have b1' := M₁.back ok.1
          have b2' := M₂.back ok.2
          have flip : ∀ {x}, ¬ le x (neg c) → ¬ le c (neg x) := fun h h' => h (neg_le' h')
          exact ⟨⟨_, _, rfl, rfl, neg t, neg c, neg s, _, b1', by simp only [neg_neg, ft],
              by simp only [neg_neg, fs], neg_le ct, neg_le sc',
              fun x a b => by
                rw [v1 _ ⟨le_trans sc' (neg_le' b), le_neg a⟩, new _ (neg_le' b) (le_neg a), a1],
              fun x a b => by
                have := old _ (neg_le' a) (flip b)
                rw [v1 _ this.1, this.2, a0],
              by rw [a0, a1]; exact fun h => h1 h.symm⟩,
            ⟨_, _, rfl, rfl, neg t, neg c, neg s, _, b2', by simp only [neg_neg, ft],
              by simp only [neg_neg, fs], neg_le ct, neg_le sc',
              fun x a b => by
                rw [v2 _ ⟨le_trans sc' (neg_le' b), le_neg a⟩, new _ (neg_le' b) (le_neg a), b1],
              fun x a b => by
                have := old _ (neg_le' a) (flip b)
                rw [v2 _ this.1, this.2, b0],
              by rw [b0, b1]; exact fun h => h2 h.symm⟩⟩
  · rintro (⟨h, e⟩ | ⟨e, h⟩ | ⟨⟨a, b, ha, hb, h⟩, ⟨a', b', ha', hb', h'⟩⟩ |
      ⟨⟨a, b, ha, hb, h⟩, ⟨a', b', ha', hb', h'⟩⟩)
    · obtain ⟨l, s, t, f, ok, fs, ft, n, n0, nk, mono, onto, val, diff⟩ := adj_iff.1 h
      have : Adj (pos (both M₁ M₂) (pair r₁ r₂) (p₁, p₂))
          (pos (both M₁ M₂) (pair r₁ r₂) (q₁, p₂)) :=
        adj_iff.2 ⟨fun j => (l j, r₂ p₂), s, t, fun x => (f x, p₂),
          ⟨ok, M₂.rest _ (M₁.order ok)⟩, by simp only [fs], by simp only [ft], n, n0, nk, mono, onto,
          fun x ix => congrArg (fun a => (a, r₂ p₂)) (val x ix),
          fun j hj h => diff j hj (congrArg Prod.fst h)⟩
      rwa [both_eq (q₁ := q₁) rfl e] at this
    · obtain ⟨l, s, t, f, ok, fs, ft, n, n0, nk, mono, onto, val, diff⟩ := adj_iff.1 h
      have : Adj (pos (both M₁ M₂) (pair r₁ r₂) (p₁, p₂))
          (pos (both M₁ M₂) (pair r₁ r₂) (p₁, q₂)) :=
        adj_iff.2 ⟨fun j => (r₁ p₁, l j), s, t, fun x => (p₁, f x),
          ⟨M₁.rest _ (M₂.order ok), ok⟩, by simp only [fs], by simp only [ft], n, n0, nk, mono, onto,
          fun x ix => congrArg (fun a => (r₁ p₁, a)) (val x ix),
          fun j hj h => diff j hj (congrArg Prod.snd h)⟩
      rwa [both_eq (p₂ := q₂) e rfl] at this
    · have := together h h'
      rwa [both_eq ha ha', both_eq hb hb'] at this
    · have := undo (together h h')
      rwa [both_eq ha ha', both_eq hb hb'] at this

end Product

/-! ### With a force -/

/-- The motion part of a play: a motion from `p` to `q` whose reading changes exactly `k` times and
that passes the positions `v 0, ..., v k`. -/
def Plays (M : Motion T P) (r : P → L) (p q : P) (k : Nat) (v : Nat → Pos M r) : Prop :=
  ∃ s t f, M.Ok s t f ∧ f s = p ∧ f t = q ∧ (∃ l, Shows (fun x => r (f x)) s t k l) ∧
    Shows (fun x => pos M r (f x)) s t k v

/-- A play of an object with falling parts. A fall takes the object from one pose of rest to
another, by any law `Fall`. The record lists each new position, with `true` after a fall and
`false` after an ordinary move. -/
inductive Played (M : Motion T P) (r : P → L) (Fall : P → P → Prop) :
    P → List (Bool × Pos M r) → P → Prop where
  | stop (p : P) : Played M r Fall p [] p
  | move {p q u : P} {k : Nat} {v : Nat → Pos M r} {rest : List (Bool × Pos M r)}
      (play : Plays M r p q k v) (more : Played M r Fall q rest u) :
      Played M r Fall p (((List.range k).map fun j => (false, v (j + 1))) ++ rest) u
  | fall {p q u : P} {rest : List (Bool × Pos M r)} (f : Fall p q)
      (more : Played M r Fall q rest u) : Played M r Fall p ((true, pos M r q) :: rest) u

/-- The one-way moves: some pose of the first position falls to some pose of the second. -/
def Drop (Fall : P → P → Prop) (C D : Pos M r) : Prop :=
  ∃ p q, pos M r p = C ∧ pos M r q = D ∧ Fall p q

/-- A route in the puzzle with two-way moves `Adj` and one-way moves `Drop`. -/
inductive Route (M : Motion T P) (r : P → L) (Fall : P → P → Prop) :
    Pos M r → List (Bool × Pos M r) → Pos M r → Prop where
  | stop (C : Pos M r) : Route M r Fall C [] C
  | move {C D E : Pos M r} {rest : List (Bool × Pos M r)} (h : Adj C D)
      (more : Route M r Fall D rest E) : Route M r Fall C ((false, D) :: rest) E
  | drop {C D E : Pos M r} {rest : List (Bool × Pos M r)} (h : Drop Fall C D)
      (more : Route M r Fall D rest E) : Route M r Fall C ((true, D) :: rest) E

theorem walk_route {Fall : P → P → Prop} {E : Pos M r} {rest : List (Bool × Pos M r)} {k : Nat} :
    ∀ {v : Nat → Pos M r}, Walk k v → Route M r Fall (v k) rest E →
      Route M r Fall (v 0) (((List.range k).map fun j => (false, v (j + 1))) ++ rest) E := by
  induction k with
  | zero => intro v _ h; exact h
  | succ k ih =>
    intro v w h
    have := ih (v := fun j => v (j + 1)) (fun j hj => w (j + 1) (by omega)) h
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.cons_append, List.map_map]
    exact .move (w 0 (by omega)) this

/-- **With a force the object is a puzzle with one-way moves.** Whatever the law of falling is, the
plays from `p` to `q` are exactly the routes from the position of `p` to the position of `q` in one
graph, with a two-way move for each neighbour and a one-way move for each fall. -/
theorem forced_is_puzzle (Fall : P → P → Prop) {p q : P} {rec : List (Bool × Pos M r)} :
    Played M r Fall p rec q ↔ Route M r Fall (pos M r p) rec (pos M r q) := by
  constructor
  · intro h
    induction h with
    | stop p => exact .stop _
    | move play _ ih =>
      obtain ⟨w, h0, hk⟩ := solid_is_puzzle.1 play
      rw [← h0]; exact walk_route w (by rw [hk]; exact ih)
    | fall f _ ih => exact .drop ⟨_, _, rfl, rfl, f⟩ ih
  · have go : ∀ {C D : Pos M r}, Route M r Fall C rec D → ∀ {p q : P}, pos M r p = C →
        pos M r q = D → Played M r Fall p rec q := by
      have still : ∀ {a b : P}, pos M r a = pos M r b → Plays M r a b 0 fun _ => pos M r a :=
        fun h => solid_is_puzzle.2 ⟨fun j hj => by omega, rfl, h⟩
      intro C D h
      induction h with
      | stop C =>
        intro p q hp hq
        exact .move (still (hp.trans hq.symm)) (.stop q)
      | @move C D E rest h _ ih =>
        intro p q hp hq
        obtain ⟨m, hm⟩ := pos_onto D
        have one : Plays M r p m 1 fun j => if j = 0 then C else D :=
          solid_is_puzzle.2 ⟨fun j hj => by rw [show j = 0 by omega]; simpa using h,
            by simp [hp], by simp [hm]⟩
        have := Played.move one (ih hm hq)
        simpa using this
      | drop h _ ih =>
        intro p q hp hq
        obtain ⟨a, b, ha, hb, f⟩ := h
        have := Played.move (still (hp.trans ha.symm)) (.fall f (ih hb hq))
        rw [hb] at this; exact this
    intro h; exact go h rfl rfl

end SolidsArePuzzles

#print axioms SolidsArePuzzles.one_play
#print axioms SolidsArePuzzles.solid_is_puzzle
#print axioms SolidsArePuzzles.readings_are_walks
#print axioms SolidsArePuzzles.undo
#print axioms SolidsArePuzzles.every_motion_plays
#print axioms SolidsArePuzzles.same_puzzle
#print axioms SolidsArePuzzles.between
#print axioms SolidsArePuzzles.every_graph_is_one
#print axioms SolidsArePuzzles.pos_both
#print axioms SolidsArePuzzles.moves_both
#print axioms SolidsArePuzzles.sharp_int
#print axioms SolidsArePuzzles.forced_is_puzzle
