-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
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
  rest : ∀ (s : T) (p : P), Ok s s fun _ => p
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
  have key : ∀ {k k' : Nat} {v v' : Nat → W} {n n' : T → Nat},
      (∀ x y, le s x → le x y → le y t → n x ≤ n y) →
      (∀ j, j ≤ k → ∃ x, In s t x ∧ n x = j) →
      (∀ x, In s t x → f x = v (n x)) → (∀ j, j < k → v j ≠ v (j + 1)) →
      (∀ x, In s t x → n x ≤ k) →
      (∀ x y, le s x → le x y → le y t → n' x ≤ n' y) →
      (∀ x, In s t x → f x = v' (n' x)) →
      ∀ m x, In s t x → n x = m → m ≤ n' x := by
    intro k k' v v' n n' mono onto val diff top mono' val' m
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
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  obtain ⟨n', n0', nk', mono', onto', val', diff'⟩ := b
  have st : le s t := by
    obtain ⟨x, ix, _⟩ := onto 0 (by omega)
    exact le_trans ix.1 ix.2
  have top : ∀ x, In s t x → n x ≤ k := fun x ix => nk ▸ mono x t ix.1 ix.2 (le_refl _)
  have top' : ∀ x, In s t x → n' x ≤ k' := fun x ix => nk' ▸ mono' x t ix.1 ix.2 (le_refl _)
  have up := key (k := k) (k' := k') mono onto val diff top mono' val'
  have down := key (k := k') (k' := k) mono' onto' val' diff' top' mono val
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
  refine ⟨fun x => n (sub x c), by rw [sub_add, n0], by rw [sub_add, nk], ?_, ?_, ?_, diff⟩
  · intro x y sx xy yt
    exact mono _ _ (down ⟨sx, le_trans xy yt⟩).1 (sub_le c xy) (down ⟨le_trans sx xy, yt⟩).2
  · intro j hj
    obtain ⟨x, ix, nx⟩ := onto j hj
    exact ⟨add x c, ⟨add_le c ix.1, add_le c ix.2⟩, by rw [sub_add, nx]⟩
  · intro x ix; exact val _ (down ix)

theorem Shows.back {f : T → W} {s t : T} {k : Nat} {v : Nat → W} (a : Shows f s t k v) :
    Shows (fun x => f (neg x)) (neg t) (neg s) k fun j => v (k - j) := by
  obtain ⟨n, n0, nk, mono, onto, val, diff⟩ := a
  have flip : ∀ {x}, In (neg t) (neg s) x → In s t (neg x) := fun h => ⟨neg_le' h.2, le_neg h.1⟩
  have top : ∀ x, In s t x → n x ≤ k := fun x ix => nk ▸ mono x t ix.1 ix.2 (le_refl _)
  refine ⟨fun x => k - n (neg x), by rw [neg_neg, nk]; omega, by rw [neg_neg, n0]; omega,
    ?_, ?_, ?_, ?_⟩
  · intro x y sx xy yt
    have := mono (neg y) (neg x) (neg_le' yt) (neg_le xy) (le_neg sx)
    show k - _ ≤ k - _
    omega
  · intro j hj
    obtain ⟨x, ix, nx⟩ := onto (k - j) (by omega)
    exact ⟨neg x, ⟨neg_le ix.2, neg_le ix.1⟩, by rw [neg_neg, nx]; omega⟩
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
  refine ⟨zero, zero, fun _ => p, M.rest _ _, rfl, rfl, fun _ => 0, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intros; exact Nat.le_refl _
  · intro j hj; exact ⟨zero, ⟨le_refl _, le_refl _⟩, by omega⟩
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
  obtain ⟨s, t, f, ok, fs, ft, n, n0, nk, mono, onto, val, diff⟩ := a
  have := val s ⟨le_refl _, M.order ok⟩
  rw [n0] at this; rw [← this, fs]

theorem Sees.last {p q : P} {k : Nat} {v : Nat → W} (a : Sees M o p q k v) : o q = v k := by
  obtain ⟨s, t, f, ok, fs, ft, n, n0, nk, mono, onto, val, diff⟩ := a
  have := val t ⟨M.order ok, le_refl _⟩
  rw [nk] at this; rw [← this, ft]

end SolidsArePuzzles
