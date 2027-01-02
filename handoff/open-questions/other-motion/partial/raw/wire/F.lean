-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import E
open Motion
namespace WirePuzzles
variable {P : Type} {n : Nat}

/-! ### Every tree, and with more ways every connected puzzle -/

/-- The rings play the part of `Z` with the positions in `l`. -/
structure Plays (Z : Puzzle P) (l : List P) (n : Nat) (ways : Nat → List (Nat → Bool))
    (look : Bar n → P) : Prop where
  inside : ∀ s, look s ∈ l
  legal : ∀ s t, (rings n ways).move s t → look t = look s ∨ Z.move (look s) (look t)
  room : ∀ s t, look s = look t → (wire n ways look).Play s 0 t
  edge : ∀ p q, p ∈ l → q ∈ l → Z.move p q → ∃ s t, look s = p ∧ look t = q ∧
    (rings n ways).move s t
  lone : ∀ p, p ∈ l → ∃ s, look s = p ∧ ∀ i j, s i = true → s j = true → i = j
  joined : ∀ s t, ∃ k, (rings n ways).Route s k t

theorem Plays.of_mem {Z : Puzzle P} {l l' : List P} {ways look}
    (h : Plays Z l n ways look) (same : ∀ p, p ∈ l ↔ p ∈ l') : Plays Z l' n ways look :=
  ⟨fun s => (same _).1 (h.inside s), h.legal, h.room,
    fun p q a b => h.edge p q ((same p).2 a) ((same q).2 b), fun p a => h.lone p ((same p).2 a),
    h.joined⟩

theorem Plays.is {Z : Puzzle P} {l : List P} {ways look}
    (h : Plays Z l n ways look) (all : ∀ p, p ∈ l) : (wire n ways look).Is Z := by
  refine ⟨fun p => (h.lone p (all p)).imp fun _ a => a.1, fun s k q => ⟨?_, fun r => ?_⟩⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | @turn _ b c _ m e ih =>
      exact .move ih ((h.legal b c m).resolve_left e)
  · suffices ∀ {p k q}, Z.Route p k q → ∀ s, look s = p →
        ∃ t, (wire n ways look).Play s k t ∧ look t = q from this r s rfl
    intro p k q r s e
    induction r with
    | stay => exact ⟨s, .stay, e⟩
    | @move k q r _ m ih =>
      obtain ⟨t, a, b⟩ := ih
      obtain ⟨u, v, c, d, step⟩ := h.edge q r (all q) (all r) m
      have a' := a.trans (h.room t u (b.trans c.symm))
      refine ⟨v, .turn a' step fun x => ?_, d⟩
      have x : look v = look u := x
      rw [d, c] at x
      rw [x] at m; exact Z.changes q m

/-- One position needs no ring. -/
theorem Plays.start (Z : Puzzle P) (p : P) (ways) : Plays Z [p] 0 ways fun _ => p := by
  refine ⟨fun _ => List.mem_singleton.2 rfl, fun _ _ _ => .inl rfl, fun s t _ => ?_, ?_, ?_, ?_⟩
  · rw [bar_zero s t]; exact .stay
  · intro a b ha hb m
    rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb] at m
    exact absurd m (Z.changes p)
  · exact fun q h => ⟨fun i => i.elim0, (List.mem_singleton.1 h).symm, fun i => i.elim0⟩
  · intro s t; rw [bar_zero s t]; exact ⟨0, .stay⟩

/-- The ways `ways`, but ring `n` has the ways `ws`. -/
def also (ways : Nat → List (Nat → Bool)) (n : Nat) (ws : List (Nat → Bool)) :
    Nat → List (Nat → Bool) := fun i => if i = n then ws else ways i

theorem also_move {ways ws} {s t : Bar n} :
    (rings n (also ways n ws)).move s t ↔ (rings n ways).move s t := by
  have : ∀ i : Fin n, also ways n ws i.1 = ways i.1 := fun i => if_neg (by have := i.2; omega)
  simp only [rings, Free, this]

open Classical in
/-- **One ring more, one position more.** While the new ring is on the bar the new position `q` is
seen, whatever the other rings do. -/
theorem Plays.add {Z : Puzzle P} {l : List P} {ways look} (fair : ∀ p q, Z.move p q → Z.move q p)
    (h : Plays Z l n ways look) {q : P} (new : q ∉ l) (ws : List (Nat → Bool)) (able : ws ≠ [])
    (good : ∀ w, w ∈ ws → Z.move (look (read n w)) q)
    (full : ∀ p, p ∈ l → Z.move p q → ∃ w, w ∈ ws ∧ look (read n w) = p) :
    Plays Z (q :: l) (n + 1) (also ways n ws) fun s => if top s = true then q else look (cut s) := by
  let L : Bar (n + 1) → P := fun s => if top s = true then q else look (cut s)
  have on : ∀ u, L (put u true) = q := fun u => by simp [L]
  have off : ∀ u, L (put u false) = look u := fun u => by simp [L]
  have here : also ways n ws n = ws := if_pos rfl
  have low : ∀ b {u v : Bar n}, (rings n ways).move u v →
      (rings (n + 1) (also ways n ws)).move (put u b) (put v b) := fun b u v m =>
    move_iff.2 (.inl ⟨by simp, by simpa using also_move.2 m⟩)
  have flip : ∀ b w, w ∈ ws →
      (rings (n + 1) (also ways n ws)).move (put (read n w) b) (put (read n w) (!b)) := fun b w m =>
    move_iff.2 (.inr ⟨by simp, by simp, w, by rwa [here], by simp⟩)
  have high : ∀ {u v k}, (rings n ways).Route u k v →
      (wire (n + 1) (also ways n ws) L).Play (put u true) 0 (put v true) := by
    intro u v k r
    induction r with
    | stay => exact .stay
    | move _ m ih => exact .still ih (low true m) ((on _).trans (on _).symm)
  have down : ∀ {u v k}, (wire n ways look).Play u k v →
      (wire (n + 1) (also ways n ws) L).Play (put u false) k (put v false) := by
    intro u v k r
    induction r with
    | stay => exact .stay
    | still _ m e ih => exact .still ih (low false m) ((off _).trans (e.trans (off _).symm))
    | turn _ m e ih =>
      exact .turn ih (low false m) fun x => e ((off _).symm.trans (x.trans (off _)))
  have lift : ∀ b {u v k}, (rings n ways).Route u k v →
      (rings (n + 1) (also ways n ws)).Route (put u b) k (put v b) := by
    intro b u v k r
    induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih (low b m)
  show Plays Z (q :: l) (n + 1) (also ways n ws) L
  refine ⟨fun s => ?_, fun s t m => ?_, fun s t e => ?_, fun p r hp hr m => ?_, fun p hp => ?_,
    fun s t => ?_⟩
  · rw [← put_cut s]
    cases top s
    · rw [off]; exact List.mem_cons_of_mem _ (h.inside _)
    · rw [on]; exact List.mem_cons_self _ _
  · rcases move_iff.1 m with ⟨a, m⟩ | ⟨a, b, w, mem, c⟩
    · rw [← put_cut s, ← put_cut t, ← a]
      cases top s
      · rw [off, off]; exact h.legal _ _ (also_move.1 m)
      · rw [on, on]; exact .inl rfl
    · rw [here] at mem
      rw [← put_cut s, ← put_cut t, b, ← a, c]
      right
      cases top s
      · rw [off, Bool.not_false, on]; exact good w mem
      · rw [on, Bool.not_true, off]; exact fair _ _ (good w mem)
  · rw [← put_cut s, ← put_cut t] at e ⊢
    cases a : top s <;> cases b : top t <;> rw [a, b] at e
    · rw [off, off] at e; exact down (h.room _ _ e)
    · rw [off, on] at e; exact absurd (e ▸ h.inside _) new
    · rw [off, on] at e; exact absurd (e.symm ▸ h.inside _) new
    · exact high (h.joined _ _).choose_spec
  · rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hr with rfl | hr'
    · exact absurd m (Z.changes _)
    · obtain ⟨w, mem, e⟩ := full r hr' (fair _ _ m)
      exact ⟨_, _, on _, (off _).trans e, flip true w mem⟩
    · obtain ⟨w, mem, e⟩ := full p hp' m
      exact ⟨_, _, (off _).trans e, on _, flip false w mem⟩
    · obtain ⟨s, t, a, b, c⟩ := h.edge p r hp' hr' m
      exact ⟨_, _, (off _).trans a, (off _).trans b, low false c⟩
  · rcases List.mem_cons.1 hp with rfl | hp'
    · refine ⟨put (fun _ => false) true, on _, fun i j a b => ?_⟩
      have : ∀ i : Fin (n + 1), put (fun _ => false) true i = true → i.1 = n := fun i a => by
        by_cases lt : i.1 < n
        · simp [put, lt] at a
        · have := i.2; omega
      exact Fin.ext ((this i a).trans (this j b).symm)
    · obtain ⟨s, e, one⟩ := h.lone p hp'
      refine ⟨put s false, (off _).trans e, fun i j a b => ?_⟩
      by_cases x : i.1 < n <;> by_cases y : j.1 < n <;> simp [put, x, y] at a b
      exact Fin.ext (by simpa using congrArg Fin.val (one _ _ a b))
  · obtain ⟨w, mem⟩ := List.exists_mem_of_ne_nil ws able
    rw [← put_cut s, ← put_cut t]
    by_cases e : top t = top s
    · rw [e]; exact (h.joined (cut s) (cut t)).imp fun _ r => lift _ r
    · obtain ⟨a, r⟩ := h.joined (cut s) (read n w)
      obtain ⟨b, r'⟩ := h.joined (read n w) (cut t)
      rw [show top t = !top s from bool_ne e]
      exact ⟨_, Route.trans (.move (lift _ r) (flip _ w mem)) (lift _ r')⟩

/-- A way from `p` that stays inside `l`. -/
inductive Inside (Z : Puzzle P) (l : List P) (p : P) : P → Prop
  | stay : Inside Z l p p
  | move {q r} : Inside Z l p q → Z.move q r → r ∈ l → Inside Z l p r

/-- Each position can be reached from each other one. -/
def Joined (Z : Puzzle P) : Prop := ∀ p q, ∃ k, Z.Route p k q

/-- **A tree.** Every move can be taken back, all positions are joined, and no walk goes on for
ever without turning straight back. For finitely many positions this is the usual meaning. -/
structure Tree (Z : Puzzle P) : Prop where
  fair : ∀ p q, Z.move p q → Z.move q p
  joined : Joined Z
  ends : ¬ Endless Z

/-- A part of a tree has a position with one neighbor only. -/
theorem leaf {Z : Puzzle P} (ends : ¬ Endless Z) (fair : ∀ p q, Z.move p q → Z.move q p)
    {l : List P} {a b : P} (ha : a ∈ l) (hb : b ∈ l) (m : Z.move a b) :
    ∃ q p, q ∈ l ∧ p ∈ l ∧ Z.move p q ∧ ∀ r, r ∈ l → Z.move r q → r = p := by
  apply Classical.byContradiction
  intro none
  have next : ∀ x : {x : P × P // x.1 ∈ l ∧ x.2 ∈ l ∧ Z.move x.1 x.2},
      ∃ y : {x : P × P // x.1 ∈ l ∧ x.2 ∈ l ∧ Z.move x.1 x.2}, y.1.1 = x.1.2 ∧ y.1.2 ≠ x.1.1 := by
    intro ⟨⟨p, q⟩, hp, hq, m⟩
    apply Classical.byContradiction
    intro no
    refine none ⟨q, p, hq, hp, m, fun r hr mr => Classical.byContradiction fun ne => ?_⟩
    exact no ⟨⟨(q, r), hq, hr, fair _ _ mr⟩, rfl, ne⟩
  let row : Nat → {x : P × P // x.1 ∈ l ∧ x.2 ∈ l ∧ Z.move x.1 x.2} := fun i =>
    Nat.rec ⟨(a, b), ha, hb, m⟩ (fun _ x => (next x).choose) i
  have step : ∀ i, (row (i + 1)).1.1 = (row i).1.2 ∧ (row (i + 1)).1.2 ≠ (row i).1.1 :=
    fun i => (next (row i)).choose_spec
  refine ends ⟨fun i => (row i).1.1, fun i => ⟨?_, ?_⟩⟩
  · show Z.move _ (row (i + 1)).1.1
    rw [(step i).1]; exact (row i).2.2.2
  · show (row (i + 1 + 1)).1.1 ≠ _
    rw [(step (i + 1)).1]; exact (step i).2

/-- Without that position the others are still joined. -/
theorem Inside.avoid {Z : Puzzle P} {l l' : List P} {q p a : P} (fair : ∀ p q, Z.move p q → Z.move q p)
    (rest : ∀ x, x ∈ l → x ≠ q → x ∈ l') (one : ∀ r, r ∈ l → Z.move r q → r = p)
    (ha : a ∈ l) (ne : a ≠ q) {b : P} (h : Inside Z l a b) :
    b ∈ l ∧ (b ≠ q → Inside Z l' a b) ∧ (b = q → Inside Z l' a p) := by
  induction h with
  | stay => exact ⟨ha, fun _ => .stay, fun e => absurd e ne⟩
  | @move b c _ m hc ih =>
    obtain ⟨hb, x, y⟩ := ih
    refine ⟨hc, fun nc => ?_, fun e => ?_⟩
    · by_cases e : b = q
      · subst e
        rw [one c hc (fair _ _ m)]; exact y rfl
      · exact .move (x e) m (rest c hc nc)
    · subst e
      have nb : b ≠ c := fun e => by subst e; exact Z.changes _ m
      rw [← one b hb m]; exact x nb

theorem tree_plays {Z : Puzzle P} (ends : ¬ Endless Z) (fair : ∀ p q, Z.move p q → Z.move q p) :
    ∀ (n : Nat) (l : List P), l.length = n + 1 → l.Nodup →
      (∀ p q, p ∈ l → q ∈ l → Inside Z l p q) →
      ∃ round look, Plays Z l n (plain round) look ∧
        ∀ i j k, round i j = true → round i k = true → j = k
  | 0, l, len, _, _ => by
    match l, len with
    | [p], _ =>
      exact ⟨fun _ _ => false, _, Plays.start Z p _, fun _ _ _ h _ => absurd h Bool.false_ne_true⟩
  | n + 1, l, len, nd, join => by
    have two : ∃ a b, a ∈ l ∧ b ∈ l ∧ Z.move a b := by
      match l, len, nd, join with
      | a :: b :: l, _, nd, join =>
        have ne : b ≠ a := fun e => by subst e; simp at nd
        cases join a b (by simp) (by simp) with
        | stay => exact absurd rfl ne
        | @move q _ i m _ =>
          have hq : q ∈ a :: b :: l := by
            cases i with
            | stay => simp
            | move _ _ h => exact h
          exact ⟨q, b, hq, by simp, m⟩
    obtain ⟨a, b, ha, hb, m⟩ := two
    obtain ⟨q, p, hq, hp, mpq, one⟩ := leaf ends fair ha hb m
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    have same : ∀ x, x ∈ q :: (s ++ t) ↔ x ∈ s ++ q :: t := fun x => by
      simp only [List.mem_cons, List.mem_append]
      constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]
    have nd' : (q :: (s ++ t)).Nodup := (List.perm_middle.nodup_iff).1 nd
    obtain ⟨new, nd'⟩ := List.nodup_cons.1 nd'
    have rest : ∀ x, x ∈ s ++ q :: t → x ≠ q → x ∈ s ++ t := fun x h ne =>
      (List.mem_cons.1 ((same x).2 h)).resolve_left ne
    have up : ∀ x, x ∈ s ++ t → x ∈ s ++ q :: t := fun x h =>
      (same x).1 (List.mem_cons_of_mem _ h)
    have len' : (s ++ t).length = n + 1 := by
      simp only [List.length_append, List.length_cons] at len ⊢; omega
    obtain ⟨round, look, play, few⟩ := tree_plays ends fair n (s ++ t) len' nd' fun x y hx hy =>
      ((join x y (up x hx) (up y hy)).avoid fair rest one (up x hx)
        (fun e => new (e ▸ hx))).2.1 fun e => new (e ▸ hy)
    have np : p ≠ q := fun e => by subst e; exact Z.changes _ mpq
    obtain ⟨u, e, lone⟩ := play.lone p (rest p hp np)
    let w : Nat → Bool := fun j => if h : j < n then u ⟨j, h⟩ else false
    have rw' : read n w = u := funext fun i => by simp [read, w]
    have := play.add fair new [w] (by simp)
      (fun v h => by rw [List.mem_singleton.1 h, rw', e]; exact mpq)
      (fun r hr mr => ⟨w, by simp, by rw [rw', e, one r (up r hr) mr]⟩)
    refine ⟨fun i => if i = n then w else round i,
      fun s => if top s = true then q else look (cut s), ?_, ?_⟩
    · have ways : plain (fun i => if i = n then w else round i) = also (plain round) n [w] := by
        funext i; simp only [plain, also]; split <;> rfl
      rw [ways]
      exact this.of_mem same
    · intro i j k
      by_cases h : i = n
      · simp only [if_pos h, w]
        intro a b
        by_cases x : j < n <;> by_cases y : k < n <;> simp [x, y] at a b
        simpa using congrArg Fin.val (lone _ _ a b)
      · simp only [if_neg h]; exact few i j k

theorem Joined.inside {Z : Puzzle P} (h : Joined Z) {l : List P} (all : ∀ p, p ∈ l) (p q : P) :
    Inside Z l p q := by
  obtain ⟨k, r⟩ := h p q
  induction r with
  | stay => exact .stay
  | move _ m ih => exact .move ih m (all _)

/-- **Every tree.** A tree with `n + 1` positions is played by `n` plain rings on one bar, each
around at most one post. -/
theorem tree_rings {Z : Puzzle P} (tree : Tree Z) (l : List P) (nd : l.Nodup) (all : ∀ p, p ∈ l)
    (n : Nat) (len : l.length = n + 1) :
    ∃ round look, (wire n (plain round) look).Is Z ∧
      ∀ i j k, round i j = true → round i k = true → j = k := by
  obtain ⟨round, look, play, few⟩ := tree_plays tree.ends tree.fair n l len nd
    fun p q _ _ => tree.joined.inside all p q
  exact ⟨round, look, play.is all, few⟩

/-- Rings that all can move join all their settings. -/
theorem rings_joined {ways : Nat → List (Nat → Bool)} : ∀ {n : Nat}, (∀ i, i < n → ways i ≠ []) →
    ∀ s t : Bar n, ∃ k, (rings n ways).Route s k t
  | 0, _, s, t => by rw [bar_zero s t]; exact ⟨0, .stay⟩
  | n + 1, h, s, t => by
    have ih := rings_joined (n := n) fun i lt => h i (by omega)
    obtain ⟨w, mem⟩ := List.exists_mem_of_ne_nil _ (h n (by omega))
    rw [← put_cut s, ← put_cut t]
    by_cases e : top t = top s
    · rw [e]; exact (ih (cut s) (cut t)).imp fun _ r => lift_route _ r
    · obtain ⟨a, r⟩ := ih (cut s) (read n w)
      obtain ⟨b, r'⟩ := ih (read n w) (cut t)
      rw [show top t = !top s from bool_ne e]
      exact ⟨_, Route.trans (.move (lift_route _ r)
        (move_iff.2 (.inr ⟨by simp, by simp, w, mem, by simp⟩))) (lift_route _ r')⟩

/-- What rings play can be taken back and is joined. -/
theorem played {Z : Puzzle P} {ways look} (is : (wire n ways look).Is Z)
    (able : ∀ i, i < n → ways i ≠ []) : (∀ p q, Z.move p q → Z.move q p) ∧ Joined Z := by
  constructor
  · intro p q m
    obtain ⟨s, rfl⟩ := is.shows p
    obtain ⟨t, a, rfl⟩ := (is.same s 1 q).2 (.move .stay m)
    have r := (is.same t 1 _).1 ⟨s, a.back (wire_fair _ _ _), rfl⟩
    cases r with
    | move r m => cases r; exact m
  · intro p q
    obtain ⟨s, rfl⟩ := is.shows p
    obtain ⟨t, rfl⟩ := is.shows q
    obtain ⟨k, r⟩ := rings_joined able s t
    have : ∃ m, (wire n ways look).Play s m t := by
      induction r with
      | stay => exact ⟨0, .stay⟩
      | move _ m ih =>
        obtain ⟨a, x⟩ := ih
        obtain ⟨b, y, _⟩ := Mech.Play.one (M := wire n ways look) m
        exact ⟨_, x.trans y⟩
    obtain ⟨m, x⟩ := this
    exact ⟨m, (is.same s m _).1 ⟨t, x, rfl⟩⟩

theorem nodup_list {l : List P} : ∃ l' : List P, l'.Nodup ∧ ∀ p, p ∈ l' ↔ p ∈ l := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨l', nd, h⟩ := ih
    by_cases m : a ∈ l'
    · refine ⟨l', nd, fun p => ⟨fun x => List.mem_cons_of_mem _ ((h p).1 x), fun x => ?_⟩⟩
      rcases List.mem_cons.1 x with rfl | x
      · exact m
      · exact (h p).2 x
    · exact ⟨a :: l', List.nodup_cons.2 ⟨m, nd⟩, fun p => by simp [h]⟩

/-- **Closed rings on one bar play exactly the trees.** A finite puzzle is played by plain rings on
one bar, whichever posts they go round and whatever is read from them, exactly when it is a tree. -/
theorem rings_iff_tree [Listed P] [Nonempty P] (Z : Puzzle P) :
    (∃ n round look, (wire n (plain round) look).Is Z) ↔ Tree Z := by
  constructor
  · intro ⟨n, round, look, is⟩
    have ⟨a, b⟩ := played is fun i _ => by simp [plain]
    exact ⟨a, b, plain_no_endless is⟩
  · intro tree
    obtain ⟨l, nd, h⟩ := nodup_list (l := (Listed.all : List P))
    have all : ∀ p, p ∈ l := fun p => (h p).2 (Listed.complete p)
    obtain ⟨p⟩ := ‹Nonempty P›
    have pos : 0 < l.length := List.length_pos_of_mem (all p)
    obtain ⟨round, look, is, _⟩ := tree_rings tree l nd all (l.length - 1) (by omega)
    exact ⟨_, round, look, is⟩

open Classical in
theorem grow {Z : Puzzle P} (fair : ∀ p q, Z.move p q → Z.move q p) (join : Joined Z) :
    ∀ (m : Nat) (rest l : List P) (n : Nat) (ways) (look : Bar n → P), rest.length = m →
      rest.Nodup → Plays Z l n ways look → (∀ i, i < n → ways i ≠ []) → (∀ p, p ∈ l ∨ p ∈ rest) →
      (∀ p, p ∈ rest → p ∉ l) →
      ∃ ways' look', (wire (n + m) ways' look').Is Z ∧ ∀ i, i < n + m → ways' i ≠ []
  | 0, rest, l, n, ways, look, len, _, play, able, all, _ => by
    have : rest = [] := List.length_eq_zero.1 len
    subst this
    exact ⟨ways, look, play.is fun p => (all p).resolve_right (List.not_mem_nil p), able⟩
  | m + 1, rest, l, n, ways, look, len, nd, play, able, all, apart => by
    have cross : ∃ q p, q ∈ rest ∧ p ∈ l ∧ Z.move p q := by
      match rest, len with
      | q :: _, _ =>
        have a := play.inside fun _ => false
        obtain ⟨k, r⟩ := join (look fun _ => false) q
        have no := apart q (List.mem_cons_self _ _)
        apply Classical.byContradiction
        intro none
        refine no ?_
        clear no
        generalize q = z at r
        induction r with
        | stay => exact a
        | @move _ x y _ m ih =>
          exact (all y).resolve_right fun h => none ⟨y, x, h, ih, m⟩
    obtain ⟨q, p, hq, hp, mpq⟩ := cross
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    have same : ∀ x, x ∈ s ++ q :: t ↔ x = q ∨ x ∈ s ++ t := fun x => by
      simp only [List.mem_cons, List.mem_append]
      constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]
    obtain ⟨new, nd'⟩ := List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 nd)
    have pick : ∀ p, ∃ w : Nat → Bool, p ∈ l → look (read n w) = p := by
      intro p
      by_cases h : p ∈ l
      · obtain ⟨u, e, _⟩ := play.lone p h
        refine ⟨fun j => if h : j < n then u ⟨j, h⟩ else false, fun _ => ?_⟩
        rw [← e]; exact congrArg look (funext fun i => by simp [read])
      · exact ⟨fun _ => false, fun x => absurd x h⟩
    let ws := (l.filter fun p => decide (Z.move p q)).map fun p => (pick p).choose
    have mem : ∀ p, p ∈ l → Z.move p q → (pick p).choose ∈ ws := fun p a b =>
      List.mem_map_of_mem _ (List.mem_filter.2 ⟨a, decide_eq_true b⟩)
    have next := play.add fair (apart q hq) ws (List.ne_nil_of_mem (mem p hp mpq))
      (fun w h => by
        obtain ⟨p, a, rfl⟩ := List.mem_map.1 h
        obtain ⟨a, b⟩ := List.mem_filter.1 a
        rw [(pick p).choose_spec a]; exact of_decide_eq_true b)
      (fun p a b => ⟨_, mem p a b, (pick p).choose_spec a⟩)
    have := grow fair join m (s ++ t) (q :: l) (n + 1) _ _
      (by simp only [List.length_append, List.length_cons] at len ⊢; omega) nd' next
      (fun i lt => by
        by_cases h : i = n
        · simp only [also, if_pos h]; exact List.ne_nil_of_mem (mem p hp mpq)
        · simp only [also, if_neg h]; exact able i (by omega))
      (fun x => by
        rcases all x with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases (same x).1 h with h | h
          · exact .inl (h ▸ List.mem_cons_self _ _)
          · exact .inr h)
      (fun x h y => by
        rcases List.mem_cons.1 y with e | y
        · exact new (e ▸ h)
        · exact apart x ((same x).2 (.inr h)) y)
    rwa [show n + 1 + m = n + (m + 1) by omega] at this

/-- **Rings with several ways.** If a ring may pass the bar at several patterns of the earlier
rings, then exactly the puzzles without one-way moves and with all positions joined are played.
Every ring has at least one pattern. -/
theorem ways_iff_joined [Listed P] [Nonempty P] (Z : Puzzle P) :
    (∃ n ways look, (∀ i, i < n → ways i ≠ []) ∧ (wire n ways look).Is Z) ↔
      (∀ p q, Z.move p q → Z.move q p) ∧ Joined Z := by
  constructor
  · exact fun ⟨n, ways, look, able, is⟩ => played is able
  · intro ⟨fair, join⟩
    obtain ⟨l, nd, h⟩ := nodup_list (l := (Listed.all : List P))
    have all : ∀ p, p ∈ l := fun p => (h p).2 (Listed.complete p)
    match l, nd, all with
    | [], _, all => obtain ⟨p⟩ := ‹Nonempty P›; exact absurd (all p) (List.not_mem_nil _)
    | p :: l, nd, all =>
      obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
      obtain ⟨ways, look, is, able⟩ := grow fair join l.length l [p] 0 (fun _ => []) _ rfl nd
        (Plays.start Z p _) (fun i h => absurd h (Nat.not_lt_zero i))
        (fun x => (List.mem_cons.1 (all x)).imp (fun e => List.mem_singleton.2 e) id)
        (fun x h y => new (List.mem_singleton.1 y ▸ h))
      exact ⟨_, ways, look, able, is⟩

/-- `n` rings show at most `2^n` positions. -/
theorem rings_needed {Z : Puzzle P} {ways look} (is : (wire n ways look).Is Z) {N : Nat}
    (name : Nat → P) (apart : ∀ i j, i < j → j < N → name i ≠ name j) : N ≤ 2 ^ n := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i, j, lt, le, e⟩ := two_share (bars n) (fun i => (is.shows (name i)).choose)
    fun _ _ => bars_complete n _
  rw [bars_length] at le
  refine apart i j lt (by omega) ?_
  rw [← (is.shows (name i)).choose_spec, ← (is.shows (name j)).choose_spec]
  exact congrArg look e
end WirePuzzles
