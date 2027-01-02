-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Base
namespace HoleFreeBars
open Tracks
open PairGates (Machine Slide put put_same put_other put_slide put_self)

variable {I J K X : Type}


section Corner

variable {S : (J → Nat) → Prop} {c : J → Nat} {i j : J}

/-- **Closing one more cell.** Two bars, and a pose `c` with one square around it that is not full.
If plays in `S` have no loop then plays in `S` without `c` have none. -/
theorem remove (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {α α' β β' : Nat} (αα : α ≠ α') (ββ : β ≠ β')
    (hi : ∀ u, S u → Slide i c u → u i = α ∨ u i = α')
    (hj : ∀ u, S u → Slide j c u → u j = β ∨ u j = β')
    (miss : ∀ u v w, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      u i = α' → w j = β' → False) (flat : Flat (poses S)) :
    Flat (poses fun p => S p ∧ p ≠ c) := by
  refine flat_of_closed fun x a w => ?_
  obtain ⟨C, f, o, h, loyal⟩ := faithful (A := poses fun p => S p ∧ p ≠ c) w.first
  obtain ⟨f', h', same⟩ := extend ij two αα ββ hi hj miss h
  have big : Walk (poses S) x a x := Walk.mono (A := poses S) (S := fun p => S p ∧ p ≠ c)
    (T := S) (fun _ h => h.1) w
  have e1 := h'.same (flat big (.stop big.first)) big.first o
  have e2 : ∀ {y z b}, Walk (poses fun p => S p ∧ p ≠ c) y b z → ∀ k, act f' y b k = act f y b k := by
    intro y z b w
    induction w with
    | stop _ => exact fun _ => rfl
    | @move y t z b o m w ih =>
      intro k
      show f' y t (act f' t b k) = f y t (act f t b k)
      rw [ih, same y t o.2 w.first.2]
  exact loyal a w ((e2 w o).symm.trans e1)

/-- The case of a pose with at most one neighbour along one of the two bars. -/
theorem remove_side (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {e : Nat}
    (miss : ∀ u, S u → Slide i c u → u i = e) (flat : Flat (poses S)) :
    Flat (poses fun p => S p ∧ p ≠ c) :=
  remove ij two (α := e) (α' := e + 1) (β := c j + 1) (β' := c j - 1) (by omega) (by omega)
    (fun u su s => .inl (miss u su s)) (fun u _ s => by have := s.one; omega)
    (fun u _ _ su _ _ s _ _ _ e1 _ => by have := miss u su s; omega) flat

open Classical in
/-- The full board has no loop: push `j` down, then `i`. -/
theorem board_flat (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) (top : J → Nat) :
    Flat (poses fun p => ∀ k, p k ≤ top k) := by
  let rank : (J → Nat) → Nat := fun p => if p j = 0 then p i else top i + p j
  let f : (J → Nat) → J → Nat := fun p =>
    if p j = 0 then put i (p i - 1) p else put j (p j - 1) p
  have r1 : ∀ {p}, p j = 0 → rank p = p i ∧ f p = put i (p i - 1) p := fun h => ⟨if_pos h, if_pos h⟩
  have r2 : ∀ {p}, p j ≠ 0 → rank p = top i + p j ∧ f p = put j (p j - 1) p := fun h =>
    ⟨if_neg h, if_neg h⟩
  have ext : ∀ {u v : J → Nat}, u i = v i → u j = v j → u = v := by
    intro u v h1 h2; funext k
    rcases two k with rfl | rfl <;> assumption
  have ji := Ne.symm ij
  have small : ∀ {p : J → Nat} {k : J}, (∀ l, p l ≤ top l) → ∀ l, put k (p k - 1) p l ≤ top l := by
    intro p k h l
    by_cases e : l = k
    · rw [e, put_same]; have := h k; omega
    · rw [put_other e]; exact h l
  have s : Simple (poses fun p => ∀ k, p k ≤ top k) fun p => ∀ k, p k ≤ top k := by
    refine simple_of_rank (t := fun _ => 0) rank f (top i + top j) ?_ (fun _ => Nat.zero_le _)
      (if_pos rfl) ?_ ?_ ?_ ?_
    · intro p o
      have := o i; have := o j
      by_cases h : p j = 0
      · rw [(r1 h).1]; omega
      · rw [(r2 h).1]; omega
    · intro p o e
      by_cases h : p j = 0
      · rw [(r1 h).1] at e; exact ext e h
      · rw [(r2 h).1] at e; omega
    · intro p o e
      have := o i
      by_cases h : p j = 0
      · rw [(r1 h).1] at e
        rw [(r1 h).1, (r1 h).2]
        refine ⟨small o, ?_, i, lower i p e⟩
        rw [(r1 (by rw [put_other ji]; exact h)).1, put_same]; omega
      · rw [(r2 h).1, (r2 h).2]
        refine ⟨small o, ?_, j, lower j p h⟩
        by_cases h' : put j (p j - 1) p j = 0
        · rw [(r1 h').1, put_other ij]; omega
        · rw [(r2 h').1, put_same]; omega
    · rintro p q o o' ⟨k, m⟩ lt
      have := o i; have := o' i; have := m.one
      by_cases h : p j = 0
      · rw [(r1 h).1] at lt
        rw [(r1 h).2]
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          rw [(r1 (e.trans h)).1] at lt
          exact ext (by rw [put_same]; omega) (by rw [put_other ji, e])
        · rw [(r2 (by omega)).1] at lt; omega
      · rw [(r2 h).1] at lt
        rw [(r2 h).2]
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          rw [(r2 (by rw [e]; exact h)).1, e] at lt; omega
        · have e := m.rest i ij
          refine ext (by rw [put_other ij, e]) ?_
          rw [put_same]
          by_cases h' : q k = 0
          · omega
          · rw [(r2 h').1] at lt; omega
    · rintro p q o o' ⟨k, m⟩ eq
      have := o i; have := o' i; have := m.one
      by_cases h : p j = 0
      · rw [(r1 h).1] at eq
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          rw [(r1 (e.trans h)).1] at eq; omega
        · rw [(r2 (by omega)).1] at eq; omega
      · rw [(r2 h).1] at eq
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          have h' : q j ≠ 0 := by rw [e]; exact h
          rw [(r2 h).2, (r2 h').2]
          refine ⟨k, j, ij, m, lower j q h', lower j p h, ?_⟩
          rw [e]; exact slide_put _ m ij
        · by_cases h' : q k = 0
          · rw [(r1 h').1] at eq; omega
          · rw [(r2 h').1] at eq; omega
  intro u v a b k l
  exact s.flat k l

end Corner

section TwoBars

variable {M : Machine I} {x y : I} {a b : Nat}

open Classical in
/-- The pose with `x` at `a` and every other bar at `b`. -/
noncomputable def cell (x : I) (a b : Nat) : I → Nat := put x a fun _ => b

open Classical in
theorem cell_x : cell x a b x = a := by unfold cell; exact put_same _ _ _

open Classical in
theorem cell_y (xy : x ≠ y) : cell x a b y = b := by unfold cell; exact put_other (Ne.symm xy) _ _

theorem cell_eq (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) {p : I → Nat} (h1 : p x = a)
    (h2 : p y = b) : p = cell x a b := by
  funext k
  rcases two k with rfl | rfl
  · rw [h1, cell_x]
  · rw [h2, cell_y xy]

/-- Two cells share a side or a corner. -/
def Near (a b a' b' : Nat) : Prop :=
  Beside a b a' b' ∨ ((a' = a + 1 ∨ a = a' + 1) ∧ (b' = b + 1 ∨ b = b' + 1))

/-- The closed cell reaches the rim of its board through closed cells that share sides or corners. -/
inductive Tied (M : Machine I) (i j : I) : Nat → Nat → Prop
  | rim {a b} : Closed M i j a b → Rim M i j a b → Tied M i j a b
  | next {a b a' b'} : Closed M i j a b → Near a b a' b' → Tied M i j a' b' → Tied M i j a b

theorem Attached.tied (h : Attached M x y a b) : Tied M x y a b := by
  induction h with
  | rim c r => exact .rim c r
  | next c s _ ih => exact .next c (.inl s) ih

/-- Close a tied cell, after the chain of closed cells that ties it to the rim. -/
theorem peel (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (h : Tied M x y a b) :
    ∀ {S : (I → Nat) → Prop}, Flat (poses S) → (∀ p, S p → ∀ k, p k ≤ M.top k) →
      (∀ p, M.Legal p → S p) → ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) := by
  have done : ∀ {a b} {S : (I → Nat) → Prop}, Closed M x y a b → (∀ p, M.Legal p → S p) →
      Flat (poses fun p => S p ∧ p ≠ cell x a b) →
      ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) := by
    intro a b S c leg flat
    refine ⟨fun p => S p ∧ p ≠ cell x a b, flat, fun _ h => h.1,
      fun p o => ⟨leg p o, ?_⟩, fun h => h.2 rfl⟩
    rintro rfl
    have h1 := o.fit x y xy
    have h2 := o.fit y x (Ne.symm xy)
    rw [cell_x, cell_y xy] at h1 h2
    exact c.2.2 ⟨h1, h2⟩
  have cut : ∀ {a b} {S : (I → Nat) → Prop}, Closed M x y a b → Flat (poses S) →
      (∀ p, M.Legal p → S p) → (∃ (i j : I) (e : Nat), i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
        ∀ u, S u → Slide i (cell x a b) u → u i = e) →
      ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) := by
    rintro a b S c flat leg ⟨i, j, e, ij, two', miss⟩
    exact done c leg (remove_side ij two' miss flat)
  have two' : ∀ k, k = y ∨ k = x := fun k => (two k).symm
  have yx := Ne.symm xy
  have cx : ∀ {a b}, cell x a b x = a := cell_x
  have cy : ∀ {a b}, cell x a b y = b := cell_y xy
  induction h with
  | @rim a b c r =>
    intro S flat low leg
    refine cut c flat leg ?_
    rcases r with r | r | r | r
    · refine ⟨x, y, 1, xy, two, fun u _ m => ?_⟩
      have := m.one; rw [cx] at this; omega
    · refine ⟨x, y, a - 1, xy, two, fun u su m => ?_⟩
      have := m.one; rw [cx] at this; have := low u su x; omega
    · refine ⟨y, x, 1, yx, two', fun u _ m => ?_⟩
      have := m.one; rw [cy] at this; omega
    · refine ⟨y, x, b - 1, yx, two', fun u su m => ?_⟩
      have := m.one; rw [cy] at this; have := low u su y; omega
  | @next a b a' b' c s _ ih =>
    intro S flat low leg
    obtain ⟨S1, flat1, sub1, leg1, out⟩ := ih flat low leg
    suffices ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S1 p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) by
      obtain ⟨S', h1, h2, h3, h4⟩ := this
      exact ⟨S', h1, fun p h => sub1 p (h2 p h), h3, h4⟩
    have bad : ∀ {u}, S1 u → u x = a' → u y = b' → False := fun {u} su h1 h2 =>
      out (cell_eq xy two h1 h2 ▸ su)
    have other : ∀ {t t' : Nat}, (t' = t + 1 ∨ t = t' + 1) →
        ∃ o, o ≠ t' ∧ ∀ u, (u = t + 1 ∨ t = u + 1) → u = o ∨ u = t' := by
      intro t t' h
      rcases h with h | h
      · exact ⟨t - 1, by omega, fun u _ => by omega⟩
      · exact ⟨t + 1, by omega, fun u _ => by omega⟩
    rcases s with s | ⟨s1, s2⟩
    rotate_left
    · obtain ⟨α, α1, α2⟩ := other s1
      obtain ⟨β, β1, β2⟩ := other s2
      refine done c leg1 (remove xy two α1 β1 (fun u _ m => α2 _ ?_) (fun u _ m => β2 _ ?_)
        (fun u v w _ sv _ _ m2 _ m4 e1 e2 => bad sv ((m2.rest x xy).trans e1)
          ((m4.rest y yx).trans e2)) flat1)
      · have := m.one; rw [cx] at this; exact this
      · have := m.one; rw [cy] at this; exact this
    refine cut c flat1 leg1 ?_
    rcases s with ⟨e, s | s⟩ | ⟨e, s | s⟩
    · refine ⟨y, x, b - 1, yx, two', fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest x xy
      rw [cy] at h1; rw [cx] at h2
      have : u y ≠ b' := fun z => bad su (by omega) z
      omega
    · refine ⟨y, x, b + 1, yx, two', fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest x xy
      rw [cy] at h1; rw [cx] at h2
      have : u y ≠ b' := fun z => bad su (by omega) z
      omega
    · refine ⟨x, y, a - 1, xy, two, fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest y yx
      rw [cx] at h1; rw [cy] at h2
      have : u x ≠ a' := fun z => bad su z (by omega)
      omega
    · refine ⟨x, y, a + 1, xy, two, fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest y yx
      rw [cx] at h1; rw [cy] at h2
      have : u x ≠ a' := fun z => bad su z (by omega)
      omega

/-- All tied cells of a list can be closed one after the other. -/
theorem peel_all (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) :
    ∀ L : List (Nat × Nat), ∃ S : (I → Nat) → Prop, Flat (poses S) ∧
      (∀ p, S p → ∀ k, p k ≤ M.top k) ∧ (∀ p, M.Legal p → S p) ∧
      ∀ c, c ∈ L → Tied M x y c.1 c.2 → ¬ S (cell x c.1 c.2)
  | [] => ⟨_, board_flat xy two M.top, fun _ h => h, fun _ o => o.low,
      fun _ h => absurd h (List.not_mem_nil _)⟩
  | c :: L => by
    obtain ⟨S, h1, h2, h3, h4⟩ := peel_all M xy two L
    by_cases t : Tied M x y c.1 c.2
    · obtain ⟨S', k1, k2, k3, k4⟩ := peel xy two t h1 h2 h3
      refine ⟨S', k1, fun p h => h2 p (k2 p h), k3, fun d hd td => ?_⟩
      cases hd with
      | head => exact k4
      | tail _ hd => exact fun h => h4 d hd td (k2 _ h)
    · refine ⟨S, h1, h2, h3, fun d hd td => ?_⟩
      cases hd with
      | head => exact absurd td t
      | tail _ hd => exact h4 d hd td

/-- **Two bars without an island have no loop.** If every closed cell of the board of two bars
reaches the rim through closed cells that share sides or corners, then any two plays with the same
ends are of the same kind: one becomes the other by undoing steps at once and by exchanging steps
of the two bars across legal squares. -/
theorem no_island (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y)
    (whole : ∀ a b, Closed M x y a b → Tied M x y a b) : Flat (table M) := by
  obtain ⟨S, flat, low, leg, out⟩ := peel_all M xy two
    ((List.range (M.top x + 1)).bind fun a => (List.range (M.top y + 1)).map fun b => (a, b))
  have e : S = M.Legal := funext fun p => propext ⟨fun sp => ?_, leg p⟩
  · rw [e] at flat; exact @flat
  · refine Classical.byContradiction fun no => ?_
    have l1 := low p sp x
    have l2 := low p sp y
    have c : Closed M x y (p x) (p y) := by
      refine ⟨l1, l2, fun ⟨h1, h2⟩ => no ⟨low p sp, fun i j ne => ?_⟩⟩
      rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
      · exact absurd rfl ne
      · exact h1
      · exact h2
      · exact absurd rfl ne
    refine out (p x, p y) (List.mem_bind.2 ⟨p x, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨p y, List.mem_range.2 (by omega), rfl⟩⟩) (whole _ _ c) ?_
    show S (cell x (p x) (p y))
    rw [← cell_eq xy two rfl rfl]; exact sp

/-- **Two bars with attached walls have no loop.** -/
theorem two_bars (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (whole : OnePiece M) :
    Flat (table M) := no_island M xy two fun a b c => (whole x y xy a b c).tied

open Classical in
/-- One bar alone has no loop. -/
theorem one_bar (M : Machine I) (one : ∀ k, k = x) : Flat (table M) := by
  have ext : ∀ {u v : I → Nat}, u x = v x → u = v := by
    intro u v h; funext k; rw [one k, h]
  have leg : ∀ {p : I → Nat}, p x ≤ M.top x → M.Legal p := fun {p} h =>
    ⟨fun k => by rw [one k]; exact h, fun i j ne => absurd ((one i).trans (one j).symm) ne⟩
  have s : Simple (table M) M.Legal := by
    refine simple_of_rank (t := fun _ => 0) (fun p => p x) (fun p => put x (p x - 1) p) (M.top x)
      (fun p o => o.low x) (leg (Nat.zero_le _)) rfl (fun p _ e => ext e) ?_ ?_ ?_
    · intro p o e
      have := o.low x
      refine ⟨leg (p := put x (p x - 1) p) (by rw [put_same]; omega), ?_, x, lower x p e⟩
      show put x (p x - 1) p x < p x
      rw [put_same]
      have : p x ≠ 0 := e
      omega
    · rintro p q _ _ ⟨k, m⟩ lt
      obtain rfl := one k
      have := m.one
      change q k < p k at lt
      exact ext (by show put k (p k - 1) p k = q k; rw [put_same]; omega)
    · rintro p q _ _ ⟨k, m⟩ eq
      obtain rfl := one k
      have := m.one
      change p k = q k at eq
      omega
  intro u v a b k l
  exact s.flat k l

end TwoBars

/-! ### Two bars around a post and three bars around nothing -/

section Loops

/-- A closed play that cannot be contracted. -/
def HasLoop (A : Table X) : Prop := ∃ x a, Walk A x a x ∧ ¬ Deform A x a []

theorem HasLoop.not_flat {A : Table X} (h : HasLoop A) : ¬ Flat A := by
  obtain ⟨x, a, w, n⟩ := h
  exact fun flat => n (flat w (.stop w.first))

/-- The board of three by three cells with a post in the middle. -/
def post : Machine Bool where
  top _ := 2
  ok
    | false, true => fun a b => ¬ (a = 1 ∧ b = 1)
    | _, _ => fun _ _ => True

/-- The ring of three bars with 2, 3 and 3 positions. -/
def ring : Machine Bar where
  top
    | .x => 1
    | .y => 2
    | .z => 2
  ok
    | .x, .y => fun a b => a = 0 ∨ b ≠ 1
    | .x, .z => fun a b => a = 1 ∨ b ≠ 1
    | _, _ => fun _ _ => True

/-- The pose of two bars. -/
def at2 (a b : Nat) : Bool → Nat
  | false => a
  | true => b

theorem post_legal {p : Bool → Nat} : (post).Legal p ↔
    p false ≤ 2 ∧ p true ≤ 2 ∧ ¬ (p false = 1 ∧ p true = 1) := by
  constructor
  · intro h; exact ⟨h.low false, h.low true, h.fit false true (by decide)⟩
  · rintro ⟨h1, h2, h3⟩
    constructor
    · rintro (_ | _)
      · exact h1
      · exact h2
    · rintro (_ | _) (_ | _) ne
      · exact absurd rfl ne
      · exact h3
      · trivial
      · exact absurd rfl ne

theorem ring_legal {p : Bar → Nat} : (ring).Legal p ↔ p .x ≤ 1 ∧ p .y ≤ 2 ∧ p .z ≤ 2 ∧
    (p .x = 0 ∨ p .y ≠ 1) ∧ (p .x = 1 ∨ p .z ≠ 1) := by
  constructor
  · intro h
    exact ⟨h.low .x, h.low .y, h.low .z, h.fit .x .y (by decide), h.fit .x .z (by decide)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    constructor
    · rintro (_ | _ | _) <;> assumption
    · rintro (_ | _ | _) (_ | _ | _) ne <;> first | exact absurd rfl ne | assumption | trivial

/-- All closed cells of the ring lie on the rims. -/
theorem ring_onePiece : OnePiece ring := by
  rintro i j ne a b c
  refine .rim c ?_
  obtain ⟨l1, l2, h⟩ := c
  cases i <;> cases j
  · exact absurd rfl ne
  · have l1 : a ≤ 1 := l1
    show a = 0 ∨ a = 1 ∨ _ ∨ _; omega
  · have l1 : a ≤ 1 := l1
    show a = 0 ∨ a = 1 ∨ _ ∨ _; omega
  · have l2 : b ≤ 1 := l2
    show _ ∨ _ ∨ b = 0 ∨ b = 1; omega
  · exact absurd rfl ne
  · exact absurd ⟨trivial, trivial⟩ h
  · have l2 : b ≤ 1 := l2
    show _ ∨ _ ∨ b = 0 ∨ b = 1; omega
  · exact absurd ⟨trivial, trivial⟩ h
  · exact absurd rfl ne

/-- Count the passages through one gap. `low` and `high` are the two sides of the gap. If no legal
square contains the pose `high`, then plays of the same kind have the same count. -/
def count (low high : X → Bool) (x y : X) (k : Int) : Int :=
  if low x && high y then k + 1 else if high x && low y then k - 1 else k

theorem count_action {A : Table X} {low high : X → Bool} (apart : ∀ x, ¬ (low x = true ∧ high x = true))
    (free : ∀ {x y z u}, A.ok x → A.ok y → A.ok z → A.ok u → A.square x y z u →
      high x = false ∧ high y = false ∧ high z = false ∧ high u = false) :
    Action A (count low high) where
  back {x y} _ _ _ k := by
    have h1 := apart x; have h2 := apart y
    unfold count
    cases lx : low x <;> cases hx : high x <;> cases ly : low y <;> cases hy : high y <;>
      simp_all <;> omega
  square {x y z u} ox oy oz ou q k := by
    obtain ⟨h1, h2, h3, h4⟩ := free ox oy oz ou q
    unfold count
    simp [h1, h2, h3, h4]

theorem step2_x {a a' b : Nat} (h : a' = a + 1 ∨ a = a' + 1) : Slide false (at2 a b) (at2 a' b) :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

theorem step2_y {a b b' : Nat} (h : b' = b + 1 ∨ b = b' + 1) : Slide true (at2 a b) (at2 a b') :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

theorem slide_y {a b b' c : Nat} (h : b' = b + 1 ∨ b = b' + 1) :
    Slide .y (at3 a b c) (at3 a b' c) :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

theorem slide_z {a b c c' : Nat} (h : c' = c + 1 ∨ c = c' + 1) :
    Slide .z (at3 a b c) (at3 a b c') :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

/-- **Two bars around a post.** With a loose wall two bars can go around in a circle. -/
theorem post_loop : HasLoop (table post) := by
  refine ⟨at2 0 0, [at2 0 1, at2 0 2, at2 1 2, at2 2 2, at2 2 1, at2 2 0, at2 1 0, at2 0 0], ?_, ?_⟩
  · have ok : ∀ {a b}, a ≤ 2 → b ≤ 2 → ¬ (a = 1 ∧ b = 1) → (table post).ok (at2 a b) :=
      fun h1 h2 h3 => post_legal.2 ⟨h1, h2, h3⟩
    exact .move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.stop (ok (by omega) (by omega) (by omega))))))))))
  · intro d
    have act := count_action (A := table post) (low := fun p => p false == 0 && p true == 0)
      (high := fun p => p false == 0 && p true == 1) (by
        intro p; simp only [Bool.and_eq_true, beq_iff_eq]; omega) (by
        rintro p q r s op oq or' os ⟨i, j, ne, m1, m2, m3, m4⟩
        have h1 := post_legal.1 op; have h2 := post_legal.1 oq
        have h3 := post_legal.1 or'; have h4 := post_legal.1 os
        have a1 := m1.one; have a2 := m2.one; have a3 := m3.one; have a4 := m4.one
        have b1 := m1.rest j (Ne.symm ne); have b2 := m2.rest i ne
        have b3 := m3.rest i ne; have b4 := m4.rest j (Ne.symm ne)
        cases i <;> cases j
        · exact absurd rfl ne
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] <;> omega
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] <;> omega
        · exact absurd rfl ne)
    have := act.same d (post_legal.2 ⟨by decide, by decide, by decide⟩) 0
    exact absurd this (by decide)

/-- **Three bars around nothing.** With all walls attached three bars can go around in a circle. -/
theorem ring_loop : HasLoop (table ring) := by
  refine ⟨at3 0 0 0, [at3 0 1 0, at3 0 2 0, at3 1 2 0, at3 1 2 1, at3 1 2 2, at3 0 2 2, at3 0 1 2,
    at3 0 0 2, at3 1 0 2, at3 1 0 1, at3 1 0 0, at3 0 0 0], ?_, ?_⟩
  · have ok : ∀ {a b c}, a ≤ 1 → b ≤ 2 → c ≤ 2 → (a = 0 ∨ b ≠ 1) → (a = 1 ∨ c ≠ 1) →
        (table ring).ok (at3 a b c) := fun h1 h2 h3 h4 h5 => ring_legal.2 ⟨h1, h2, h3, h4, h5⟩
    exact .move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.stop (ok (by omega) (by omega) (by omega) (by omega) (by omega))))))))))))))
  · intro d
    -- the pose `(0, 1, 0)` has legal neighbours along `y` only
    have only : ∀ {p q b}, (table ring).ok p → (table ring).ok q → Slide b p q →
        (p .x == 0 && p .y == 1) = true → b = .y := by
      intro p q b op oq m h
      have h1 := ring_legal.1 op; have h2 := ring_legal.1 oq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases slide_cases m with ⟨_, e1, e2, e3⟩ | ⟨e, _⟩ | ⟨_, e1, e2, e3⟩
      · omega
      · exact e
      · omega
    have act := count_action (A := table ring) (low := fun p => p .x == 0 && p .y == 0 && p .z == 0)
      (high := fun p => p .x == 0 && p .y == 1 && p .z == 0) (by
        intro p; simp only [Bool.and_eq_true, beq_iff_eq]; omega) (by
        rintro p q r s op oq or' os ⟨i, j, ne, m1, m2, m3, m4⟩
        have no : ∀ {u v w : Bar → Nat} {a b : Bar}, (table ring).ok u → (table ring).ok v →
            (table ring).ok w → a ≠ b → Slide a u v → Slide b u w →
            (u .x == 0 && u .y == 1 && u .z == 0) = false := by
          intro u v w a b ou ov ow ab n1 n2
          refine Bool.eq_false_iff.2 fun h => ab ?_
          have h := (Bool.and_eq_true _ _ ▸ h).1
          exact (only ou ov n1 h).trans (only ou ow n2 h).symm
        exact ⟨no op oq os ne m1 m3, no oq op or' ne m1.back m2, no or' os oq ne m4.back m2.back,
          no os or' op ne m4 m3.back⟩)
    have := act.same d (ring_legal.2 ⟨by decide, by decide, by decide, by decide, by decide⟩) 0
    exact absurd this (by decide)

/-- **How many bars a loop needs.** One bar never has a loop. Two bars can have one, but only around
a loose wall. Three bars with attached walls can have one. So the least number of bars for a loop
is two with loose walls and three without them. -/
theorem bars_for_a_loop :
    (∀ (I : Type) (M : Machine I) (x : I), (∀ k, k = x) → ¬ HasLoop (table M)) ∧
    (∃ M : Machine Bool, HasLoop (table M)) ∧
    (∀ (I : Type) (M : Machine I) (x y : I), x ≠ y → (∀ k, k = x ∨ k = y) → OnePiece M →
      ¬ HasLoop (table M)) ∧
    ∃ M : Machine Bar, OnePiece M ∧ HasLoop (table M) :=
  ⟨fun _ M _ one h => h.not_flat (one_bar M one), ⟨post, post_loop⟩,
    fun _ M _ _ xy two whole h => h.not_flat (two_bars M xy two whole),
    ring, ring_onePiece, ring_loop⟩

end Loops
end HoleFreeBars
