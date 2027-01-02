/-!
WORK IN PROGRESS. Everything stated below is proved. The other direction of the classification is
missing.

All kinds of rods. Here a rod may have any rule about its plates and not only a wish list.

Prepend `UniversalPuzzle.lean` and `PuzzleLimits.lean`.

What is proved:

* `every_loop_shrinks` and `no_ring`. Take a collection of kinds of rods that is safely tight, in the
  sense of Schwerdtfeger (https://arxiv.org/abs/1312.4524). Then every closed solution of every
  machine with such rods shrinks through triangles and squares. So no ring of five or more positions
  is such a machine, however many plates are hidden.
* Tools for the other direction: rods can be joined, hidden and turned over (`Made`), and a bridge
  with all rules about two plates gives a rule about three plates (`triple_of_bridge`).

Missing. Every collection that is not safely tight should make every finite puzzle with reversible
moves. The expressibility theorem of Gopalan, Kolaitis, Maneva and Papadimitriou
(https://arxiv.org/abs/cs/0609072) says this for solution spaces. It is not proved here yet.
-/

set_option autoImplicit false

namespace RodKindsAll

open UniversalPuzzle PuzzleLimits

variable {I J K P : Type} {n : Nat}

/-! ### Kinds of rods -/

/-- A kind of rod. It has `ends` ends, and `allows` says which settings of its ends it permits. -/
structure Kind where
  ends : Nat
  allows : (Fin ends → Bool) → Prop

/-- What an end of a rod feels. It is attached to a plate, or to a wall with a fixed value. -/
def touch (s : I → Bool) : I ⊕ Bool → Bool
  | .inl i => s i
  | .inr b => b

/-- A rod of a kind from the collection `S`. Every end is attached to a plate or to a wall. Several
ends may be attached to the same plate. -/
structure Rod (S : Kind → Prop) (I : Type) where
  kind : Kind
  known : S kind
  place : Fin kind.ends → I ⊕ Bool

variable {S : Kind → Prop}

/-- The rod permits the state `s`. -/
def Rod.Fits (r : Rod S I) (s : I → Bool) : Prop := r.kind.allows fun k => touch s (r.place k)

/-- Every rod of the collection `F`, which may be infinite, permits the state `s`. -/
def Obeys (F : Rod S I → Prop) (s : I → Bool) : Prop := ∀ r, F r → r.Fits s

/-- The state `t` can be reached from `s` by moving one plate at a time through legal states. -/
inductive Reaches (L : (I → Bool) → Prop) (s : I → Bool) : (I → Bool) → Prop
  | stay : L s → Reaches L s s
  | step {t u} : Reaches L s t → OneMove t u → L u → Reaches L s u

/-- No rod of this kind can be attached to two plates and to walls so that it says exactly "at least
one of these two plates is in". -/
def OrFree (R : Kind) : Prop :=
  ¬ ∃ f : Fin R.ends → Bool ⊕ Bool, ∀ x : Bool → Bool,
    R.allows (fun k => touch x (f k)) ↔ x false = true ∨ x true = true

/-- No rod of this kind can be attached to two plates and to walls so that it says exactly "these two
plates are never both in". -/
def NandFree (R : Kind) : Prop :=
  ¬ ∃ f : Fin R.ends → Bool ⊕ Bool, ∀ x : Bool → Bool,
    R.allows (fun k => touch x (f k)) ↔ x false = false ∨ x true = false

/-- Some ends of the rod are glued together. The map `f` names the plate of every end. -/
def Kind.glue (R : Kind) (f : Fin R.ends → Fin n) (x : Fin n → Bool) : Prop :=
  R.allows fun k => x (f k)

/-- However the ends are glued together, three legal settings that can be reached from each other can
reach their majority as well. So every connected part of the legal settings is described by rules
about two plates. -/
def Bijunctive (R : Kind) : Prop :=
  ∀ (n : Nat) (f : Fin R.ends → Fin n) (x y z : Fin n → Bool),
    Reaches (R.glue f) x y → Reaches (R.glue f) x z → Reaches (R.glue f) x (middle x y z)

/-- The collection is safely tight. -/
def SafelyTight (S : Kind → Prop) : Prop :=
  (∀ R, S R → Bijunctive R) ∨ (∀ R, S R → OrFree R) ∨ (∀ R, S R → NandFree R)

/-! ### Without "at least one of these two" -/

open Classical in
/-- The plate `i` is taken out. -/
noncomputable def drop (s : I → Bool) (i : I) : I → Bool := fun j => if j = i then false else s j

theorem drop_at (s : I → Bool) (i : I) : drop s i i = false := if_pos rfl

theorem drop_ne (s : I → Bool) {i j : I} (h : j ≠ i) : drop s i j = s j := if_neg h

theorem drop_comm (s : I → Bool) (i j : I) : drop (drop s i) j = drop (drop s j) i := by
  funext x
  by_cases hi : x = i <;> by_cases hj : x = j <;> simp [drop, hi, hj]

theorem drop_move {s : I → Bool} {i : I} (h : s i = true) : OneMove s (drop s i) :=
  ⟨i, by rw [drop_at, h]; simp, fun _ hj => drop_ne s hj⟩

/-- If two plates can be taken out one without the other, then both can be taken out together. -/
def Sinks (L : (I → Bool) → Prop) : Prop :=
  ∀ s i j, i ≠ j → s i = true → s j = true → L s → L (drop s i) → L (drop s j) →
    L (drop (drop s i) j)

open Classical in
/-- Rods that can't say "at least one of these two" have this property. -/
theorem sinks_of_orFree (free : ∀ R, S R → OrFree R) (F : Rod S I → Prop) : Sinks (Obeys F) := by
  intro s i j ij si sj hs hi hj r hr
  apply Classical.byContradiction
  intro bad
  refine free r.kind r.known ⟨fun k => match r.place k with
    | .inl x => if x = i then .inl false else if x = j then .inl true else .inr (s x)
    | .inr b => .inr b, fun x => ?_⟩
  have key : ∀ t : I → Bool, t i = x false → t j = x true → (∀ y, y ≠ i → y ≠ j → t y = s y) →
      (fun k => touch x (match r.place k with
        | .inl x => if x = i then .inl false else if x = j then .inl true else .inr (s x)
        | .inr b => .inr b)) = fun k => touch t (r.place k) := by
    intro t ti tj rest
    funext k
    cases r.place k with
    | inr b => rfl
    | inl y =>
      by_cases yi : y = i
      · subst yi; simp [touch, ti]
      · by_cases yj : y = j
        · subst yj; simp [touch, tj, yi]
        · simp [touch, yi, yj, rest y yi yj]
  cases a : x false <;> cases b : x true
  · rw [key (drop (drop s i) j) (by rw [drop_ne _ ij, drop_at, a]) (by rw [drop_at, b])
      (fun y yi yj => by rw [drop_ne _ yj, drop_ne _ yi])]
    exact ⟨fun h => absurd h bad, fun h => by simp at h⟩
  · rw [key (drop s i) (by rw [drop_at, a]) (by rw [drop_ne _ (Ne.symm ij), sj, b])
      (fun y yi _ => by rw [drop_ne _ yi])]
    exact ⟨fun _ => Or.inr rfl, fun _ => hi r hr⟩
  · rw [key (drop s j) (by rw [drop_ne _ ij, si, a]) (by rw [drop_at, b])
      (fun y _ yj => by rw [drop_ne _ yj])]
    exact ⟨fun _ => Or.inl rfl, fun _ => hj r hr⟩
  · rw [key s (by rw [si, a]) (by rw [sj, b]) (fun _ _ _ => rfl)]
    exact ⟨fun _ => Or.inl rfl, fun _ => hs r hr⟩

/-- Plates of the list `A` are taken out one after the other until no further one can be taken out.
The last argument says how the list of the shown positions grows. -/
inductive Fall (L : (I → Bool) → Prop) (read : (I → Bool) → P) (A : List I) :
    (I → Bool) → (I → Bool) → (List P → List P) → Prop
  | rest {s} : L s → (∀ i, i ∈ A → s i = true → ¬ L (drop s i)) → Fall L read A s s id
  | go {s t i f} : L s → i ∈ A → s i = true → Fall L read A (drop s i) t f →
      Fall L read A s t fun r => f (note (read s) (read (drop s i)) r)

section Falling

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {A : List I}
  {s t u v : I → Bool} {f g : List P → List P} {i : I} {l l' : List I} {r r' : List P}

/-- How many plates of the list are in. -/
def level (A : List I) (s : I → Bool) : Nat := (A.filter s).length

theorem level_drop (hi : i ∈ A) (si : s i = true) : level A (drop s i) < level A s := by
  have le : ∀ A : List I, level A (drop s i) ≤ level A s := by
    intro A
    induction A with
    | nil => exact Nat.le_refl _
    | cons a A ih =>
      by_cases ai : a = i
      · subst ai
        simp only [level, List.filter_cons, drop_at, si] at ih ⊢
        simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
        omega
      · simp only [level, List.filter_cons, drop_ne s ai] at ih ⊢
        cases s a <;> simp <;> omega
  induction A with
  | nil => exact absurd hi (List.not_mem_nil _)
  | cons a A ih =>
    by_cases ai : a = i
    · subst ai
      have h := le A
      simp only [level, List.filter_cons, drop_at, si] at h ⊢
      simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
      omega
    · have h := ih ((List.mem_cons.1 hi).resolve_left (Ne.symm ai))
      simp only [level, List.filter_cons, drop_ne s ai] at h ⊢
      cases s a <;> simp <;> omega

theorem Fall.legal (h : Fall L read A s t f) : L s := by
  cases h <;> assumption

theorem Fall.mono (h : Fall L read A s t f) : ∀ {a b : List P}, Alike Z a b → Alike Z (f a) (f b) := by
  induction h with
  | rest _ _ => exact fun h => h
  | go _ _ _ _ ih => exact fun h => ih (h.note _ _)

/-- Taking out plates comes to an end. -/
theorem fall_exists (A : List I) : ∀ (m : Nat) (s : I → Bool), level A s ≤ m → L s →
    ∃ t f, Fall L read A s t f := by
  intro m
  induction m with
  | zero =>
    intro s hm hs
    refine ⟨s, id, .rest hs fun i hi si _ => ?_⟩
    have := level_drop hi si
    omega
  | succ m ih =>
    intro s hm hs
    by_cases more : ∃ i, i ∈ A ∧ s i = true ∧ L (drop s i)
    · obtain ⟨i, hi, si, h⟩ := more
      obtain ⟨t, f, F⟩ := ih (drop s i) (by have := level_drop hi si; omega) h
      exact ⟨t, _, .go hs hi si F⟩
    · exact ⟨s, id, .rest hs fun i hi si h => more ⟨i, hi, si, h⟩⟩

theorem note_head (p q : P) (r : List P) : ∃ r', note p q (p :: r) = q :: r' := by
  by_cases e : p = q
  · rw [e, note_same]; exact ⟨r, rfl⟩
  · rw [note_new e]; exact ⟨_, rfl⟩

/-- There is only one lowest state, and all ways down to it are alike. -/
theorem fall_unique (sinks : Sinks L) (follows : Follows L read Z) (A : List I) :
    ∀ (m : Nat) {s t u : I → Bool} {f g : List P → List P}, level A s ≤ m →
      Fall L read A s t f → Fall L read A s u g →
      t = u ∧ ∀ r, Alike Z (f (read s :: r)) (g (read s :: r)) := by
  intro m
  induction m with
  | zero =>
    intro s t u f g hm a b
    cases a with
    | rest _ _ =>
      cases b with
      | rest _ _ => exact ⟨rfl, fun _ => .refl _⟩
      | go _ hi si _ => have := level_drop hi si; omega
    | go _ hi si _ => have := level_drop hi si; omega
  | succ m ih =>
    intro s t u f g hm a b
    cases a with
    | rest hs stop =>
      cases b with
      | rest _ _ => exact ⟨rfl, fun _ => .refl _⟩
      | go _ hi si b => exact absurd b.legal (stop _ hi si)
    | @go _ _ i f hs hi si a =>
      cases b with
      | rest _ stop => exact absurd a.legal (stop _ hi si)
      | @go _ _ j g _ hj sj b =>
        have li := level_drop hi si
        have lj := level_drop hj sj
        by_cases ij : i = j
        · subst ij
          obtain ⟨e, h⟩ := ih (by omega) a b
          refine ⟨e, fun r => ?_⟩
          obtain ⟨r', e'⟩ := note_head (read s) (read (drop s i)) r
          show Alike Z (f (note _ _ _)) (g (note _ _ _))
          rw [e']
          exact h r'
        · have low := sinks s i j ij si sj hs a.legal b.legal
          have cj : drop s i j = true := by rw [drop_ne s (Ne.symm ij)]; exact sj
          have di : drop s j i = true := by rw [drop_ne s ij]; exact si
          obtain ⟨w, h, H⟩ := fall_exists (read := read) A _ _ (Nat.le_refl _) low
          have H' : Fall L read A (drop (drop s j) i) w h := drop_comm s i j ▸ H
          obtain ⟨e1, h1⟩ := ih (by omega) a (.go a.legal hj cj H)
          obtain ⟨e2, h2⟩ := ih (by omega) b (.go b.legal hi di H')
          refine ⟨e1.trans e2.symm, fun r => ?_⟩
          obtain ⟨r1, e1'⟩ := note_head (read s) (read (drop s i)) r
          obtain ⟨r2, e2'⟩ := note_head (read s) (read (drop s j)) r
          show Alike Z (f (note _ _ _)) (g (note _ _ _))
          have A1 := h1 r1
          have A2 := h2 r2
          rw [← e1'] at A1
          rw [← e2', drop_comm s j i] at A2
          refine A1.trans (.trans ?_ A2.symm)
          refine H.mono ?_
          refine square_alike r (follows _ _ hs a.legal (drop_move si))
            (follows _ _ a.legal low (drop_move cj)) (follows _ _ hs b.legal (drop_move sj)) ?_
          have m := drop_move di
          rw [drop_comm s j i] at m
          exact follows _ _ b.legal low m

/-- A common way down can be cancelled. -/
theorem Fall.cancel (follows : Follows L read Z) (F : Fall L read A s t f) :
    ∀ {a b : List P}, Alike Z (f (read s :: a)) (f (read s :: b)) →
      Alike Z (read s :: a) (read s :: b) := by
  induction F with
  | rest _ _ => exact fun h => h
  | @go s t i f hs _ si F ih =>
    intro a b h
    obtain ⟨a', ea⟩ := note_head (read s) (read (drop s i)) a
    obtain ⟨b', eb⟩ := note_head (read s) (read (drop s i)) b
    have h' : Alike Z (f (note (read s) (read (drop s i)) (read s :: a)))
        (f (note (read s) (read (drop s i)) (read s :: b))) := h
    rw [ea, eb] at h'
    have h2 := ih h'
    rw [← ea, ← eb] at h2
    by_cases c : read s = read (drop s i)
    · rw [c, note_same, note_same] at h2
      rw [c]; exact h2
    · rw [note_new c, note_new c] at h2
      have move := drop_move si
      have one := (follows _ _ hs F.legal move).resolve_left c
      have two := (follows _ _ F.legal hs move.symm).resolve_left (Ne.symm c)
      exact ((Alike.back a one two).symm.trans (h2.cons _)).trans (Alike.back b one two)

/-- Going along a play and then down is like going down at once. -/
theorem fall_after (sinks : Sinks L) (follows : Follows L read Z) (T : Tour L read s l r t) :
    (∀ i, i ∈ l → i ∈ A) → ∀ {u v : I → Bool} {f g : List P → List P},
      Fall L read A s u f → Fall L read A t v g → u = v ∧ Alike Z (g r) (f [read s]) := by
  induction T with
  | stay _ =>
    intro _ u v f g a b
    obtain ⟨e, h⟩ := fall_unique sinks follows A _ (Nat.le_refl _) a b
    exact ⟨e, (h []).symm⟩
  | @step l r t w i T diff same hw ih =>
    intro sub u v f g a b
    have hi := sub i (List.mem_cons_self _ _)
    have sub' : ∀ i, i ∈ l → i ∈ A := fun i h => sub i (List.mem_cons_of_mem _ h)
    cases ti : t i with
    | true =>
      have e : w = drop t i := by
        funext j
        by_cases ji : j = i
        · subst ji
          rw [drop_at]
          revert diff
          rw [ti]
          cases w j <;> simp
        · rw [drop_ne t ji, same j ji]
      subst e
      obtain ⟨e, h⟩ := ih sub' a (.go T.finish hi ti b)
      exact ⟨e, h⟩
    | false =>
      have wi : w i = true := by
        revert diff
        rw [ti]
        cases w i <;> simp
      have e : t = drop w i := by
        funext j
        by_cases ji : j = i
        · subst ji; rw [drop_at, ti]
        · rw [drop_ne w ji, same j ji]
      obtain ⟨x, k, H⟩ := fall_exists (read := read) A _ t (Nat.le_refl _) T.finish
      obtain ⟨e1, h1⟩ := ih sub' a H
      have H' : Fall L read A (drop w i) x k := e ▸ H
      obtain ⟨e2, h2⟩ := fall_unique sinks follows A _ (Nat.le_refl _) b (.go hw hi wi H')
      refine ⟨e1.trans e2.symm, .trans ?_ h1⟩
      obtain ⟨r1, er⟩ := T.head
      obtain ⟨r2, er2⟩ := note_head (read t) (read w) r1
      have h3 := h2 r2
      rw [← er2, ← er, ← e] at h3
      refine h3.trans (H.mono ?_)
      by_cases c : read t = read w
      · rw [c, note_same, note_same]; exact .refl _
      · rw [note_new c, note_new (Ne.symm c), er]
        have move : OneMove t w := ⟨i, diff, same⟩
        have one := (follows _ _ T.finish hw move).resolve_left c
        have two := (follows _ _ hw T.finish move.symm).resolve_left (Ne.symm c)
        exact Alike.back r1 one two

/-- Two plays with the same ends show solutions that differ by small changes. -/
theorem sinks_alike (sinks : Sinks L) (follows : Follows L read Z) (T : Tour L read s l r t)
    (T' : Tour L read s l' r' t) : Alike Z r r' := by
  obtain ⟨u, f, a⟩ := fall_exists (read := read) (l ++ l') _ s (Nat.le_refl _) T.start
  obtain ⟨v, g, b⟩ := fall_exists (read := read) (l ++ l') _ t (Nat.le_refl _) T.finish
  have h1 := (fall_after sinks follows T (fun i h => List.mem_append.2 (Or.inl h)) a b).2
  have h2 := (fall_after sinks follows T' (fun i h => List.mem_append.2 (Or.inr h)) a b).2
  obtain ⟨r1, e1⟩ := T.head
  obtain ⟨r2, e2⟩ := T'.head
  subst e1; subst e2
  exact b.cancel follows (h1.trans h2.symm)

end Falling

/-! ### Without "these two are never both in" -/

/-- Every plate is moved to its other position. -/
def turned (s : I → Bool) : I → Bool := fun i => !s i

theorem turned_turned (s : I → Bool) : turned (turned s) = s := by
  funext i; simp [turned]

theorem not_same {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  revert h
  cases a <;> cases b <;> simp

/-- Seen from the other side a tour is a tour again. -/
theorem Tour.turned {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool} {l : List I}
    {r : List P} (T : Tour L read s l r t) :
    Tour (fun s => L (turned s)) (fun s => read (turned s)) (turned s) l r (turned t) := by
  induction T with
  | stay h =>
    have e : read s = (fun s => read (RodKindsAll.turned s)) (RodKindsAll.turned s) := by
      show _ = read _
      rw [turned_turned]
    rw [e]
    exact .stay (by rw [turned_turned]; exact h)
  | @step l r t u i _ a b h ih =>
    have T' := ih.step (u := RodKindsAll.turned u) (i := i)
      (not_same a)
      (fun j hj => by show (!u j) = (!t j); rw [b j hj]) (by rw [turned_turned]; exact h)
    have e : note (read (RodKindsAll.turned (RodKindsAll.turned t)))
        (read (RodKindsAll.turned (RodKindsAll.turned u))) r = note (read t) (read u) r := by
      rw [turned_turned, turned_turned]
    exact e ▸ T'

/-- The kind of rod seen from the other side. -/
def Kind.turned (R : Kind) : Kind := ⟨R.ends, fun x => R.allows (RodKindsAll.turned x)⟩

/-- A wall is turned as well. A plate stays where it is attached. -/
def swap : I ⊕ Bool → I ⊕ Bool
  | .inl i => .inl i
  | .inr b => .inr (!b)

theorem touch_swap (s : I → Bool) (p : I ⊕ Bool) : touch s (swap p) = !touch (turned s) p := by
  cases p <;> simp [touch, turned, swap]

theorem turned_free {R : Kind} (free : NandFree R) : OrFree R.turned := by
  intro ⟨f, h⟩
  refine free ⟨fun k => swap (f k), fun x => ?_⟩
  have e : (fun k : Fin R.ends => touch x (swap (f k))) = turned fun k => touch (turned x) (f k) :=
    funext fun k => touch_swap x (f k)
  refine (iff_of_eq (congrArg R.allows e)).trans ((h (turned x)).trans ?_)
  show (!x false) = true ∨ (!x true) = true ↔ _
  cases x false <;> cases x true <;> simp

/-- The collection of all kinds seen from the other side. -/
def Other (S : Kind → Prop) (R : Kind) : Prop := ∃ R', S R' ∧ R = R'.turned

/-- Rods that can't say "never both" sink when they are seen from the other side. -/
theorem sinks_of_nandFree (free : ∀ R, S R → NandFree R) (F : Rod S I → Prop) :
    Sinks fun s => Obeys F (turned s) := by
  let G : Rod (Other S) I → Prop := fun r => ∃ r' : Rod S I, F r' ∧
    r = ⟨r'.kind.turned, ⟨r'.kind, r'.known, rfl⟩, fun k => swap (r'.place k)⟩
  have h : Sinks (Obeys G) :=
    sinks_of_orFree (fun R ⟨R', a, e⟩ => by rw [e]; exact turned_free (free R' a)) G
  have same : (fun s => Obeys F (turned s)) = Obeys G := by
    funext s
    have one : ∀ r : Rod S I, (turned fun k => touch s (swap (r.place k))) =
        fun k => touch (turned s) (r.place k) := fun r => funext fun k => by
      show (!touch s (swap (r.place k))) = _
      rw [touch_swap, Bool.not_not]
    apply propext
    constructor
    · intro all r ⟨r', hr, e⟩
      subst e
      show r'.kind.allows (turned fun k => touch s (swap (r'.place k)))
      rw [one]
      exact all r' hr
    · intro all r hr
      have h : r.kind.allows (turned fun k => touch s (swap (r.place k))) := all _ ⟨r, hr, rfl⟩
      rw [one] at h
      exact h
  rw [same]
  exact h

/-! ### Every connected part closed under majority -/

/-- The plates that serve as names for the ends of a rod. Ends at the same place get the same name. -/
noncomputable def name {m : Nat} {α : Type} (place : Fin m → α) (k : Fin m) : Fin m :=
  @Classical.epsilon _ ⟨k⟩ fun k' => place k' = place k

theorem name_place {m : Nat} {α : Type} (place : Fin m → α) (k : Fin m) :
    place (name place k) = place k :=
  @Classical.epsilon_spec _ (fun k' => place k' = place k) ⟨k, rfl⟩

theorem name_eq {m : Nat} {α : Type} {place : Fin m → α} {k j : Fin m} (h : place k = place j) :
    name place k = name place j := by
  unfold name
  rw [h]

open Classical in
/-- What the named ends feel. Every other end is set to zero. -/
noncomputable def felt {m : Nat} (place : Fin m → I ⊕ Bool) (s : I → Bool) (k : Fin m) : Bool :=
  if name place k = k then touch s (place k) else false

theorem felt_name {m : Nat} (place : Fin m → I ⊕ Bool) (s : I → Bool) :
    (fun k => felt place s (name place k)) = fun k => touch s (place k) := by
  funext k
  unfold felt
  rw [if_pos (name_eq (name_place place k)), name_place place k]

theorem middle_felt {m : Nat} (place : Fin m → I ⊕ Bool) (x y z : I → Bool) :
    middle (felt place x) (felt place y) (felt place z) = felt place (middle x y z) := by
  funext k
  show maj (felt place x k) (felt place y k) (felt place z k) = felt place (middle x y z) k
  unfold felt
  split
  · cases place k with
    | inl i => rfl
    | inr b => cases b <;> rfl
  · rfl

section Parts

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool}

theorem Reaches.start (h : Reaches L s t) : L s := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Reaches.finish (h : Reaches L s t) : L t := by
  cases h <;> assumption

theorem Reaches.trans (h : Reaches L s t) (h' : Reaches L t u) : Reaches L s u := by
  induction h' with
  | stay _ => exact h
  | step _ a b ih => exact .step ih a b

theorem Reaches.symm (h : Reaches L s t) : Reaches L t s := by
  induction h with
  | stay h => exact .stay h
  | step h a b ih => exact (Reaches.step (.stay b) a.symm h.finish).trans ih

theorem Reaches.tour (h : Reaches L s t) (read : (I → Bool) → P) : ∃ l r, Tour L read s l r t := by
  induction h with
  | stay h => exact ⟨_, _, .stay h⟩
  | step _ a b ih =>
    obtain ⟨l, r, T⟩ := ih
    obtain ⟨i, d, e⟩ := a
    exact ⟨_, _, T.step d e b⟩

theorem reaches_of_tour {l : List I} {r : List P} (T : Tour L read s l r t) : Reaches L s t := by
  induction T with
  | stay h => exact .stay h
  | step _ a b h ih => exact .step ih ⟨_, a, b⟩ h

/-- The part of the legal states that can be reached from `s`. -/
theorem Tour.inside {l : List I} {r : List P} (T : Tour L read s l r t) :
    Tour (Reaches L s) read s l r t := by
  induction T with
  | stay h => exact .stay (.stay h)
  | step T a b h ih => exact ih.step a b (.step (reaches_of_tour T) ⟨_, a, b⟩ h)

/-- One rod sees a walk of the machine as a walk of its own. -/
theorem felt_reaches {m : Nat} {allows : (Fin m → Bool) → Prop} (place : Fin m → I ⊕ Bool)
    (ok : ∀ s, L s → allows fun k => touch s (place k)) (h : Reaches L s t) :
    Reaches (fun x : Fin m → Bool => allows fun k => x (name place k)) (felt place s)
      (felt place t) := by
  have legal : ∀ s, L s → allows fun k => felt place s (name place k) := fun s hs => by
    rw [felt_name]; exact ok s hs
  induction h with
  | stay h => exact .stay (legal _ h)
  | @step t u _ move hu ih =>
    obtain ⟨i, _, e⟩ := move
    by_cases c : felt place u = felt place t
    · rw [c]; exact ih
    · refine .step ih ?_ (legal _ hu)
      have at_i : ∀ k, felt place u k ≠ felt place t k → place k = .inl i ∧ name place k = k := by
        intro k ne
        unfold felt at ne
        by_cases n : name place k = k
        · rw [if_pos n, if_pos n] at ne
          refine ⟨?_, n⟩
          cases p : place k with
          | inr b => rw [p] at ne; exact absurd rfl ne
          | inl j =>
            rw [p] at ne
            by_cases ji : j = i
            · rw [ji]
            · exact absurd (e j ji) ne
        · rw [if_neg n, if_neg n] at ne
          exact absurd rfl ne
      have : ∃ k, felt place u k ≠ felt place t k := Classical.byContradiction fun no =>
        c (funext fun k => Classical.byContradiction fun ne => no ⟨k, ne⟩)
      obtain ⟨k, ne⟩ := this
      refine ⟨k, ne, fun j jk => Classical.byContradiction fun ne' => jk ?_⟩
      obtain ⟨p, n⟩ := at_i k ne
      obtain ⟨p', n'⟩ := at_i j ne'
      rw [← n, ← n']
      exact name_eq (p'.trans p.symm)

/-- If the connected parts of every rod kind are closed under majority, then so are the connected
parts of every machine. -/
theorem parts_closed (two : ∀ R, S R → Bijunctive R) (F : Rod S I → Prop) (s : I → Bool) :
    Closed (Reaches (Obeys F) s) := by
  have legal : ∀ x y z, Reaches (Obeys F) x y → Reaches (Obeys F) x z →
      Obeys F (middle x y z) := by
    intro x y z hy hz r hr
    have hy' := felt_reaches (allows := r.kind.allows) r.place (fun s hs => hs r hr) hy
    have hz' := felt_reaches (allows := r.kind.allows) r.place (fun s hs => hs r hr) hz
    have h := (two r.kind r.known _ (name r.place) _ _ _ hy' hz').finish
    rw [middle_felt] at h
    have h' : r.kind.allows fun k => felt r.place (middle x y z) (name r.place k) := h
    rw [felt_name] at h'
    exact h'
  intro x y z hx hy hz
  have xy := hx.symm.trans hy
  have go : ∀ w, Reaches (Obeys F) x w → Reaches (Obeys F) x (middle x y w) := by
    intro w hw
    induction hw with
    | stay h =>
      have e : middle x y x = x := funext fun _ => maj_outer rfl rfl
      rw [e]; exact .stay h
    | @step t u ht move hu ih =>
      have lu := legal x y u xy (.step ht move hu)
      obtain ⟨i, _, e⟩ := move
      have off : ∀ j, j ≠ i → middle x y u j = middle x y t j := fun j hj => by
        show maj _ _ (u j) = maj _ _ (t j)
        rw [e j hj]
      by_cases c : middle x y u i = middle x y t i
      · have same : middle x y u = middle x y t := funext fun j => by
          by_cases ji : j = i
          · rw [ji]; exact c
          · exact off j ji
        rw [same]; exact ih
      · exact .step ih ⟨i, c, off⟩ lu
  exact hx.trans (go z (hx.symm.trans hz))

end Parts

/-! ### The limit -/

/-- **Every closed walk shrinks.** Take any machine, finite or not, whose rods are of kinds from a
safely tight collection. If the reading follows a puzzle, then any two plays with the same ends show
solutions that differ by small changes. -/
theorem plays_alike (tight : SafelyTight S) (F : Rod S I → Prop) {read : (I → Bool) → P}
    {Z : Puzzle P} (follows : Follows (Obeys F) read Z) {s t : I → Bool} {l l' : List I}
    {r r' : List P} (T : Tour (Obeys F) read s l r t) (T' : Tour (Obeys F) read s l' r' t) :
    Alike Z r r' := by
  rcases tight with two | free | free
  · have closed := parts_closed two F s
    have follows' : Follows (Reaches (Obeys F) s) read Z := fun a b ha hb =>
      follows a b ha.finish hb.finish
    obtain ⟨l0, r0, T0, nd⟩ := (Tour.inside T).shortest closed
    exact (tour_alike closed follows' (Tour.inside T) T0 nd).trans
      (tour_alike closed follows' (Tour.inside T') T0 nd).symm
  · exact sinks_alike (sinks_of_orFree free F) follows T T'
  · refine sinks_alike (read := fun s => read (turned s)) (sinks_of_nandFree free F) ?_
      (Tour.turned T) (Tour.turned T')
    intro a b ha hb ⟨i, d, e⟩
    exact follows _ _ ha hb ⟨i, not_same d, fun j hj => by
      show (!b j) = (!a j); rw [e j hj]⟩

/-- **The limit.** If a machine with rods from a safely tight collection plays the puzzle `Z`, then
every closed solution of `Z` can be shrunk to nothing by small changes. The number of plates and rods
and the reading do not matter. -/
theorem every_loop_shrinks (tight : SafelyTight S) {F : Rod S I → Prop} {read : (I → Bool) → P}
    {Z : Puzzle P} {d : Nat} (T : Plays (Obeys F) read Z d) {p : P} {r : List P}
    (loop : Path Z p r p) : Alike Z r [p] := by
  obtain ⟨s, hs, e⟩ := T.shows p
  obtain ⟨l, tour⟩ := lift_path T loop hs e hs e
  have h := plays_alike tight F (follows_of_plays T) tour (.stay hs)
  rw [e] at h
  exact h

/-- **No ring of five or more positions** is a machine with rods from a safely tight collection. -/
theorem no_ring (tight : SafelyTight S) {n : Nat} (big : 5 ≤ n) (F : Rod S I → Prop)
    (read : (I → Bool) → Fin n) (d : Nat) : ¬ Plays (Obeys F) read (ring n) d := by
  intro T
  obtain ⟨r, path, e⟩ := ring_round big
  have h := ((every_loop_shrinks tight T path).wind big).2
  rw [e] at h
  have h' : (n : Int) = 0 := h
  omega

/-- The legal states of a machine as a puzzle of their own. A move moves one plate. -/
def own (L : (I → Bool) → Prop) : Puzzle (I → Bool) where
  move s t := L s ∧ L t ∧ OneMove s t
  changes _ h := let ⟨_, _, _, a, _⟩ := h; a rfl

/-- In the machine itself there are no triangles. So every closed play shrinks to nothing by leaving
out moves there and back and by going around a square the other way. -/
theorem closed_play_shrinks (tight : SafelyTight S) (F : Rod S I → Prop) :
    NoTriangle (own (Obeys F)) ∧ ∀ {s : I → Bool} {r : List (I → Bool)},
      Path (own (Obeys F)) s r s → Obeys F s → Alike (own (Obeys F)) r [s] := by
  have follows : Follows (Obeys F) id (own (Obeys F)) := fun a b ha hb m => Or.inr ⟨ha, hb, m⟩
  constructor
  · intro a b c ⟨_, _, i, ai, ao⟩ ⟨_, _, j, bj, bo⟩ ⟨_, _, k, ck, co⟩
    by_cases ij : i = j
    · subst ij
      by_cases ki : k = i
      · subst ki
        revert ai bj ck
        cases a k <;> cases b k <;> cases c k <;> decide
      · exact ck ((ao k ki).symm.trans (bo k ki).symm)
    · by_cases ki : k = i
      · subst ki
        have h1 := ao j (Ne.symm ij)
        have h2 := co j (Ne.symm ij)
        exact bj (h2.symm.trans h1.symm)
      · have h1 := bo i ij
        have h2 := co i (Ne.symm ki)
        exact ai (h1.symm.trans h2.symm)
  · intro s r path hs
    have go : ∀ {t r}, Path (own (Obeys F)) s r t → ∃ l, Tour (Obeys F) id s l r t := by
      intro t r path
      induction path with
      | stay => exact ⟨[], .stay hs⟩
      | @move r t u _ m ih =>
        obtain ⟨l, T⟩ := ih
        obtain ⟨_, hu, i, a, b⟩ := m
        have T' := T.step a b hu
        have ne : (id t : I → Bool) ≠ id u := fun e => a (congrFun e i).symm
        rw [note_new ne] at T'
        exact ⟨_, T'⟩
    obtain ⟨l, T⟩ := go path
    exact plays_alike tight F follows T (.stay hs)

end RodKindsAll

#print axioms RodKindsAll.every_loop_shrinks
#print axioms RodKindsAll.no_ring
#print axioms RodKindsAll.closed_play_shrinks

namespace RodKindsAll

open UniversalPuzzle PuzzleLimits

variable {I J K P H : Type} {n : Nat} {S : Kind → Prop}

/-! ### Sets of states that can be made with hidden plates -/

instance : Listed Empty := ⟨[], fun e => e.elim⟩

instance : Listed Unit := ⟨[()], fun _ => List.mem_cons_self _ _⟩

instance {α β : Type} [Listed α] [Listed β] : Listed (α ⊕ β) where
  all := Listed.all.map .inl ++ Listed.all.map .inr
  complete a := by cases a <;> simp [Listed.complete]

/-- The machine `M` has hidden plates, and the rest of it behaves exactly like the set `L`. It shows
only states of `L` and all of them, hidden moves join any two hidden settings of one state, and for
every move of `L` some hidden setting fits before and after the move. -/
structure Shadow (L : (I → Bool) → Prop) (M : (I → Bool) → (H → Bool) → Prop) : Prop where
  fit : ∀ x h, M x h → L x
  fill : ∀ x, L x → ∃ h, M x h
  joined : ∀ x h g, M x h → M x g → Reaches (M x) h g
  shared : ∀ x y, L x → L y → OneMove x y → ∃ h, M x h ∧ M y h

/-- The set `L` can be made with finitely many hidden plates and rods of the kinds in `S`. -/
def Made (S : Kind → Prop) (L : (I → Bool) → Prop) : Prop :=
  ∃ (H : Type) (_ : Listed H) (F : List (Rod S (I ⊕ H))),
    Shadow L fun x h => Obeys (· ∈ F) (join x h)

theorem Made.congr {L L' : (I → Bool) → Prop} (m : Made S L) (e : ∀ x, L x ↔ L' x) : Made S L' :=
  (funext fun x => propext (e x) : L = L') ▸ m

theorem join_eta (s : I ⊕ H → Bool) : join (fun i => s (.inl i)) (fun h => s (.inr h)) = s := by
  funext i; cases i <;> rfl

theorem join_left {x y : I → Bool} (h : H → Bool) (m : OneMove x y) :
    OneMove (join x h) (join y h) := by
  obtain ⟨i, a, b⟩ := m
  refine ⟨.inl i, a, fun j hj => ?_⟩
  cases j with
  | inl j => exact b j fun e => hj (e ▸ rfl)
  | inr _ => rfl

theorem join_right (x : I → Bool) {h g : H → Bool} (m : OneMove h g) :
    OneMove (join x h) (join x g) := by
  obtain ⟨i, a, b⟩ := m
  refine ⟨.inr i, a, fun j hj => ?_⟩
  cases j with
  | inr j => exact b j fun e => hj (e ▸ rfl)
  | inl _ => rfl

/-- A walk is carried over by a map that turns every move into a move or into no move. -/
theorem Reaches.map {L : (I → Bool) → Prop} {L' : (J → Bool) → Prop} {s t : I → Bool}
    (φ : (I → Bool) → J → Bool) (ok : ∀ s, L s → L' (φ s))
    (one : ∀ s t, OneMove s t → φ t = φ s ∨ OneMove (φ s) (φ t)) (h : Reaches L s t) :
    Reaches L' (φ s) (φ t) := by
  induction h with
  | stay h => exact .stay (ok _ h)
  | @step t u _ m hu ih =>
    rcases one _ _ m with e | e
    · rw [e]; exact ih
    · exact .step ih e (ok _ hu)

theorem moves_congr {x y : I → Bool} {φ ψ : (I → Bool) → J → Bool} (e : φ = ψ)
    (h : ψ y = ψ x ∨ OneMove (ψ x) (ψ y)) : φ y = φ x ∨ OneMove (φ x) (φ y) := e ▸ h

/-- A rod is attached elsewhere. -/
def Rod.move (σ : I → J ⊕ Bool) (r : Rod S I) : Rod S J :=
  ⟨r.kind, r.known, fun k => match r.place k with | .inl i => σ i | .inr b => .inr b⟩

theorem Rod.move_fits (σ : I → J ⊕ Bool) (r : Rod S I) (s : J → Bool) :
    (r.move σ).Fits s ↔ r.Fits fun i => touch s (σ i) := by
  unfold Rod.Fits
  have e : (fun k => touch s ((r.move σ).place k)) =
      fun k => touch (fun i => touch s (σ i)) (r.place k) := by
    funext k
    show touch s (match r.place k with | .inl i => σ i | .inr b => .inr b) = _
    cases r.place k <;> rfl
  exact iff_of_eq (congrArg r.kind.allows e)

theorem obeys_move (σ : I → J ⊕ Bool) (F : List (Rod S I)) (s : J → Bool) :
    Obeys (· ∈ F.map (Rod.move σ)) s ↔ Obeys (· ∈ F) fun i => touch s (σ i) := by
  constructor
  · intro h r hr
    exact (r.move_fits σ s).1 (h _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  · intro h r hr
    obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
    exact e ▸ (r'.move_fits σ s).2 (h r' hr')

theorem obeys_append (F G : List (Rod S I)) (s : I → Bool) :
    Obeys (· ∈ F ++ G) s ↔ Obeys (· ∈ F) s ∧ Obeys (· ∈ G) s := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append.2 (Or.inl hr)),
      fun r hr => h r (List.mem_append.2 (Or.inr hr))⟩
  · intro ⟨a, b⟩ r hr
    rcases List.mem_append.1 hr with h | h
    · exact a r h
    · exact b r h

/-- No rod, no condition. -/
theorem made_all : Made S fun _ : I → Bool => True := by
  have ok : ∀ s : I ⊕ Empty → Bool, Obeys (· ∈ ([] : List (Rod S (I ⊕ Empty)))) s :=
    fun _ r hr => absurd hr (List.not_mem_nil r)
  refine ⟨Empty, inferInstance, [], fun _ _ _ => trivial, fun _ _ => ⟨fun e => e.elim, ok _⟩,
    fun _ h g _ _ => ?_, fun _ _ _ _ _ => ⟨fun e => e.elim, ok _, ok _⟩⟩
  have e : g = h := funext fun e => e.elim
  rw [e]
  exact .stay (ok _)

/-- One rod makes the set of states that it permits. -/
theorem made_rod {R : Kind} (known : S R) (f : Fin R.ends → I ⊕ Bool) :
    Made S fun x : I → Bool => R.allows fun k => touch x (f k) := by
  let r : Rod S (I ⊕ Empty) := Rod.move (fun i => .inl (.inl i)) ⟨R, known, f⟩
  have same : ∀ x (h : Empty → Bool), Obeys (· ∈ [r]) (join x h) ↔
      R.allows fun k => touch x (f k) := by
    intro x h
    constructor
    · intro all
      exact (Rod.move_fits _ ⟨R, known, f⟩ _).1 (all r (List.mem_cons_self _ _))
    · intro a r' hr
      rw [List.mem_singleton.1 hr]
      exact (Rod.move_fits _ ⟨R, known, f⟩ _).2 a
  refine ⟨Empty, inferInstance, [r], fun x h a => (same x h).1 a,
    fun x a => ⟨fun e => e.elim, (same x _).2 a⟩, fun x h g a _ => ?_,
    fun x y a b _ => ⟨fun e => e.elim, (same x _).2 a, (same y _).2 b⟩⟩
  have e : g = h := funext fun e => e.elim
  rw [e]
  exact .stay a

/-- Two sets on the same plates can be made together. -/
theorem Made.and {L L' : (I → Bool) → Prop} (m : Made S L) (m' : Made S L') :
    Made S fun x => L x ∧ L' x := by
  obtain ⟨H, _, F, A⟩ := m
  obtain ⟨H', _, F', B⟩ := m'
  let σ : I ⊕ H → (I ⊕ (H ⊕ H')) ⊕ Bool
    | .inl i => .inl (.inl i)
    | .inr h => .inl (.inr (.inl h))
  let σ' : I ⊕ H' → (I ⊕ (H ⊕ H')) ⊕ Bool
    | .inl i => .inl (.inl i)
    | .inr h => .inl (.inr (.inr h))
  have same : ∀ x h h', Obeys (· ∈ F.map (Rod.move σ) ++ F'.map (Rod.move σ')) (join x (join h h')) ↔
      Obeys (· ∈ F) (join x h) ∧ Obeys (· ∈ F') (join x h') := by
    intro x h h'
    rw [obeys_append, obeys_move, obeys_move]
    have e1 : (fun i => touch (join x (join h h')) (σ i)) = join x h := by
      funext i; cases i <;> rfl
    have e2 : (fun i => touch (join x (join h h')) (σ' i)) = join x h' := by
      funext i; cases i <;> rfl
    rw [e1, e2]
  refine ⟨H ⊕ H', inferInstance, F.map (Rod.move σ) ++ F'.map (Rod.move σ'), ?_, ?_, ?_, ?_⟩
  · intro x h a
    rw [← join_eta h, same] at a
    exact ⟨A.fit _ _ a.1, B.fit _ _ a.2⟩
  · intro x ⟨a, b⟩
    obtain ⟨h, ha⟩ := A.fill x a
    obtain ⟨h', hb⟩ := B.fill x b
    exact ⟨join h h', (same _ _ _).2 ⟨ha, hb⟩⟩
  · intro x h g a b
    rw [← join_eta h, same] at a
    rw [← join_eta g, same] at b
    have one := (A.joined x _ _ a.1 b.1).map (L' := fun h => Obeys
      (· ∈ F.map (Rod.move σ) ++ F'.map (Rod.move σ')) (join x h))
      (fun k => join k fun i => h (.inr i)) (fun k hk => (same _ _ _).2 ⟨hk, a.2⟩)
      (fun _ _ m => Or.inr (join_left _ m))
    have two := (B.joined x _ _ a.2 b.2).map (L' := fun h => Obeys
      (· ∈ F.map (Rod.move σ) ++ F'.map (Rod.move σ')) (join x h))
      (fun k => join (fun i => g (.inl i)) k) (fun k hk => (same _ _ _).2 ⟨b.1, hk⟩)
      (fun _ _ m => Or.inr (join_right _ m))
    have all := one.trans two
    have e1 := join_eta h
    have e2 := join_eta g
    exact e1 ▸ e2 ▸ all
  · intro x y ⟨a, a'⟩ ⟨b, b'⟩ m
    obtain ⟨h, h1, h2⟩ := A.shared x y a b m
    obtain ⟨h', h1', h2'⟩ := B.shared x y a' b' m
    exact ⟨join h h', (same _ _ _).2 ⟨h1, h1'⟩, (same _ _ _).2 ⟨h2, h2'⟩⟩

/-- Some plates of a set that can be made may be hidden. -/
theorem Made.hide [Listed K] {L : (I ⊕ K → Bool) → Prop} {L' : (I → Bool) → Prop} (m : Made S L)
    (A : Shadow L' fun x k => L (join x k)) : Made S L' := by
  obtain ⟨H, _, F, B⟩ := m
  let σ : (I ⊕ K) ⊕ H → (I ⊕ (K ⊕ H)) ⊕ Bool
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr k) => .inl (.inr (.inl k))
    | .inr h => .inl (.inr (.inr h))
  have same : ∀ x k h, Obeys (· ∈ F.map (Rod.move σ)) (join x (join k h)) ↔
      Obeys (· ∈ F) (join (join x k) h) := by
    intro x k h
    rw [obeys_move]
    have e : (fun i => touch (join x (join k h)) (σ i)) = join (join x k) h := by
      funext i
      rcases i with (i | k) | h <;> rfl
    rw [e]
  refine ⟨K ⊕ H, inferInstance, F.map (Rod.move σ), ?_, ?_, ?_, ?_⟩
  · intro x h a
    rw [← join_eta h, same] at a
    exact A.fit _ _ (B.fit _ _ a)
  · intro x a
    obtain ⟨k, hk⟩ := A.fill x a
    obtain ⟨h, hh⟩ := B.fill _ hk
    exact ⟨join k h, (same _ _ _).2 hh⟩
  · intro x h g a b
    rw [← join_eta h, same] at a
    rw [← join_eta g, same] at b
    have slide : ∀ k h h', Obeys (· ∈ F) (join (join x k) h) → Obeys (· ∈ F) (join (join x k) h') →
        Reaches (fun h => Obeys (· ∈ F.map (Rod.move σ)) (join x h)) (join k h) (join k h') := by
      intro k h h' a b
      exact (B.joined _ _ _ a b).map (fun h => join k h) (fun h hh => (same _ _ _).2 hh)
        (fun _ _ m => Or.inr (join_right _ m))
    have go : ∀ k k', Reaches (fun k => L (join x k)) k k' → ∀ h h',
        Obeys (· ∈ F) (join (join x k) h) → Obeys (· ∈ F) (join (join x k') h') →
        Reaches (fun h => Obeys (· ∈ F.map (Rod.move σ)) (join x h)) (join k h) (join k' h') := by
      intro k k' w
      induction w with
      | stay _ => exact slide k
      | @step k1 k2 w1 m hk ih =>
        intro h h' a b
        obtain ⟨g, g1, g2⟩ := B.shared _ _ w1.finish hk (join_right x m)
        exact (Reaches.step (ih h g a g1) (join_left g m) ((same _ _ _).2 g2)).trans
          (slide k2 g h' g2 b)
    have all := go _ _ (A.joined x _ _ (B.fit _ _ a) (B.fit _ _ b)) _ _ a b
    rw [join_eta, join_eta] at all
    exact all
  · intro x y a b m
    obtain ⟨k, k1, k2⟩ := A.shared x y a b m
    obtain ⟨h, h1, h2⟩ := B.shared _ _ k1 k2 (join_left k m)
    exact ⟨join k h, (same _ _ _).2 h1, (same _ _ _).2 h2⟩

/-- The plates of a set that can be made may be attached to different plates and to walls. -/
theorem Made.attach {L : (I → Bool) → Prop} (m : Made S L) (σ : I → J ⊕ Bool)
    (inj : ∀ i i' j, σ i = .inl j → σ i' = .inl j → i = i') :
    Made S fun y : J → Bool => L fun i => touch y (σ i) := by
  obtain ⟨H, _, F, A⟩ := m
  let τ : I ⊕ H → (J ⊕ H) ⊕ Bool
    | .inl i => match σ i with | .inl j => .inl (.inl j) | .inr b => .inr b
    | .inr h => .inl (.inr h)
  have same : ∀ y h, Obeys (· ∈ F.map (Rod.move τ)) (join y h) ↔
      Obeys (· ∈ F) (join (fun i => touch y (σ i)) h) := by
    intro y h
    rw [obeys_move]
    have e : (fun i => touch (join y h) (τ i)) = join (fun i => touch y (σ i)) h := by
      funext i
      cases i with
      | inl i =>
        show touch (join y h) (match σ i with | .inl j => .inl (.inl j) | .inr b => .inr b) =
          touch y (σ i)
        cases σ i <;> rfl
      | inr h => rfl
    rw [e]
  refine ⟨H, inferInstance, F.map (Rod.move τ), ?_, ?_, ?_, ?_⟩
  · intro y h a
    exact A.fit _ _ ((same _ _).1 a)
  · intro y a
    obtain ⟨h, hh⟩ := A.fill _ a
    exact ⟨h, (same _ _).2 hh⟩
  · intro y h g a b
    exact (A.joined _ _ _ ((same _ _).1 a) ((same _ _).1 b)).map (fun h => h)
      (fun h hh => (same _ _).2 hh) (fun _ _ m => Or.inr m)
  · intro x y a b ⟨j, d, e⟩
    by_cases c : ∃ i, σ i = .inl j
    · obtain ⟨i, hi⟩ := c
      have move : OneMove (fun i => touch x (σ i)) (fun i => touch y (σ i)) := by
        refine ⟨i, by show touch y (σ i) ≠ touch x (σ i); rw [hi]; exact d, fun i' ne => ?_⟩
        show touch y (σ i') = touch x (σ i')
        cases h : σ i' with
        | inr b => rfl
        | inl j' => exact e j' fun jj => ne (inj i' i j (by rw [h, jj]) hi)
      obtain ⟨h, h1, h2⟩ := A.shared _ _ a b move
      exact ⟨h, (same _ _).2 h1, (same _ _).2 h2⟩
    · have eq : (fun i => touch y (σ i)) = fun i => touch x (σ i) := by
        funext i
        cases h : σ i with
        | inr b => rfl
        | inl j' => exact e j' fun jj => c ⟨i, by rw [h, jj]⟩
      obtain ⟨h, hh⟩ := A.fill _ a
      exact ⟨h, (same _ _).2 hh, (same _ _).2 (by rw [eq]; exact hh)⟩

end RodKindsAll

namespace RodKindsAll

open UniversalPuzzle PuzzleLimits

variable {I J K P H : Type} {n : Nat} {S : Kind → Prop}

/-! ### Rules about two and three plates -/

/-- Hiding one plate. Two settings of one plate are always joined, so there is less to check. -/
theorem Made.hide_one {L : (I → Bool) → Bool → Prop} {L' : (I → Bool) → Prop}
    (m : Made S fun s : I ⊕ Unit → Bool => L (fun i => s (.inl i)) (s (.inr ())))
    (fit : ∀ x b, L x b → L' x) (fill : ∀ x, L' x → ∃ b, L x b)
    (shared : ∀ x y, L' x → L' y → OneMove x y → ∃ b, L x b ∧ L y b) : Made S L' := by
  refine m.hide ⟨fun x h a => fit x _ a, fun x a => ?_, fun x h g a b => ?_, fun x y a b m => ?_⟩
  · obtain ⟨b, hb⟩ := fill x a
    exact ⟨fun _ => b, hb⟩
  · by_cases e : g () = h ()
    · have e' : g = h := funext fun _ => e
      rw [e']; exact .stay a
    · exact .step (.stay a) ⟨(), e, fun j hj => absurd rfl hj⟩ b
  · obtain ⟨c, h1, h2⟩ := shared x y a b m
    exact ⟨fun _ => c, h1, h2⟩

/-- Hiding two plates. -/
theorem Made.hide_two {L : (I → Bool) → Bool → Bool → Prop} {L' : (I → Bool) → Prop}
    (m : Made S fun s : I ⊕ Bool → Bool =>
      L (fun i => s (.inl i)) (s (.inr false)) (s (.inr true)))
    (fit : ∀ x a b, L x a b → L' x) (fill : ∀ x, L' x → ∃ a b, L x a b)
    (corner : ∀ x a b, L x a b → L x (!a) (!b) → L x a (!b) ∨ L x (!a) b)
    (shared : ∀ x y, L' x → L' y → OneMove x y → ∃ a b, L x a b ∧ L y a b) : Made S L' := by
  have one : ∀ (x : I → Bool) (h g : Bool → Bool), L x (h false) (h true) →
      L x (g false) (g true) → (g false = h false ∨ g true = h true) →
      Reaches (fun k : Bool → Bool => L x (k false) (k true)) h g := by
    intro x h g a b e
    by_cases e1 : g false = h false
    · by_cases e2 : g true = h true
      · have e' : g = h := funext fun c => by cases c <;> assumption
        rw [e']; exact .stay a
      · exact .step (.stay a) ⟨true, e2, fun c hc => by cases c <;> simp_all⟩ b
    · have e2 := e.resolve_left e1
      exact .step (.stay a) ⟨false, e1, fun c hc => by cases c <;> simp_all⟩ b
  refine m.hide ⟨fun x h a => fit x _ _ a, fun x a => ?_, fun x h g a b => ?_, fun x y a b m => ?_⟩
  · obtain ⟨b, c, hb⟩ := fill x a
    exact ⟨fun d => bif d then c else b, hb⟩
  · have a' : L x (h false) (h true) := a
    have b' : L x (g false) (g true) := b
    by_cases e : g false = h false ∨ g true = h true
    · exact one x h g a b e
    · have e1 : g false = !h false := by
        revert e; cases g false <;> cases h false <;> simp
      have e2 : g true = !h true := by
        revert e; cases g true <;> cases h true <;> simp
      rw [e1, e2] at b'
      rcases corner x _ _ a' b' with c | c
      · have w : L x ((fun d => bif d then !h true else h false) false)
          ((fun d => bif d then !h true else h false) true) := c
        exact (one x h (fun d => bif d then !h true else h false) a w (Or.inl rfl)).trans
          (one x (fun d => bif d then !h true else h false) g w b (Or.inr e2))
      · have w : L x ((fun d => bif d then h true else !h false) false)
          ((fun d => bif d then h true else !h false) true) := c
        exact (one x h (fun d => bif d then h true else !h false) a w (Or.inr rfl)).trans
          (one x (fun d => bif d then h true else !h false) g w b (Or.inl e1))
  · obtain ⟨c, d, h1, h2⟩ := shared x y a b m
    exact ⟨fun e => bif e then d else c, h1, h2⟩

open Classical in
/-- The plate `i` is put at `b`. -/
noncomputable def put (s : I → Bool) (i : I) (b : Bool) : I → Bool :=
  fun j => if j = i then b else s j

theorem put_at (s : I → Bool) (i : I) (b : Bool) : put s i b i = b := if_pos rfl

theorem put_ne (s : I → Bool) {i j : I} (b : Bool) (h : j ≠ i) : put s i b j = s j := if_neg h

theorem put_self (s : I → Bool) (i : I) : put s i (s i) = s := by
  funext j
  by_cases h : j = i
  · rw [h, put_at]
  · rw [put_ne _ _ h]

theorem put_move {s t : I → Bool} {i : I} (h : ∀ j, j ≠ i → t j = s j) (b : Bool) :
    put t i b = put s i b := by
  funext j
  by_cases e : j = i
  · rw [e, put_at, put_at]
  · rw [put_ne _ _ e, put_ne _ _ e, h j e]

/-- The two places of a pair. -/
def pairAt (p q : J ⊕ Bool) (c : Bool) : J ⊕ Bool := bif c then q else p

open Classical in
/-- **The position of a plate can be turned over** if the set keeps its states when this plate is put
at `b`. The helper plate stands for the other position. It is tied to the plate by one rule. -/
theorem Made.turn {L : (I → Bool) → Prop} (m : Made S L) (i : I) (b : Bool)
    (up : ∀ s, L s → L (put s i b))
    (tie : Made S fun x : Bool → Bool => x false = (!b) ∨ x true = (!b)) :
    Made S fun s => L (put s i (!s i)) := by
  have m1 := m.attach (J := I ⊕ Unit) (fun j => if j = i then .inl (.inr ()) else .inl (.inl j))
    (by
      intro j j' k h h'
      by_cases e : j = i
      · by_cases e' : j' = i
        · rw [e, e']
        · simp only [if_pos e, if_neg e'] at h h'
          rw [← h'] at h; simp at h
      · by_cases e' : j' = i
        · simp only [if_neg e, if_pos e'] at h h'
          rw [← h'] at h; simp at h
        · simp only [if_neg e, if_neg e'] at h h'
          rw [← h'] at h
          simpa using h)
  have m2 := tie.attach (J := I ⊕ Unit) (pairAt (.inl (.inl i)) (.inl (.inr ())))
    (by
      intro c c' k h h'
      cases c <;> cases c' <;> simp [pairAt] at h h' <;> first | rfl | (rw [← h'] at h; simp at h))
  have m3 := (m1.and m2).congr (L' := fun s => L (put (fun j => s (.inl j)) i (s (.inr ()))) ∧
      (s (.inl i) = (!b) ∨ s (.inr ()) = (!b))) (by
    intro s
    have e : (fun j => touch s (if j = i then .inl (.inr ()) else .inl (.inl j))) =
        put (fun j => s (.inl j)) i (s (.inr ())) := by
      funext j
      by_cases h : j = i
      · rw [h, put_at, if_pos rfl]; rfl
      · rw [put_ne _ _ h, if_neg h]; rfl
    rw [e]
    exact Iff.rfl)
  refine Made.hide_one (L := fun s c => L (put s i c) ∧ (s i = (!b) ∨ c = (!b))) m3 ?_ ?_ ?_
  · intro s c ⟨h, k⟩
    by_cases e : c = !s i
    · rw [← e]; exact h
    · have e1 : s i = !b := by
        revert k e
        cases s i <;> cases c <;> cases b <;> simp
      have h' := up _ h
      have e2 : put (put s i c) i b = put s i b := put_move (fun j hj => put_ne _ _ hj) b
      rw [e2] at h'
      rw [e1, Bool.not_not]; exact h'
  · intro s h
    exact ⟨_, h, by cases s i <;> cases b <;> simp⟩
  · intro s t hs ht ⟨j, d, o⟩
    have hs' : L (put s i (!s i)) := hs
    have ht' : L (put t i (!t i)) := ht
    by_cases ji : j = i
    · subst ji
      have e : ∀ c, put t j c = put s j c := put_move o
      rw [e] at ht'
      have : L (put s j (!b)) := by
        revert hs' ht' d
        cases s j <;> cases t j <;> cases b <;> simp <;> intros <;> assumption
      exact ⟨!b, ⟨this, Or.inr rfl⟩, by rw [e]; exact this, Or.inr rfl⟩
    · have e : t i = s i := o i (Ne.symm ji)
      exact ⟨!s i, ⟨hs', by cases s i <;> cases b <;> simp⟩, by
        rw [e] at ht'; exact ⟨ht', by rw [e]; cases s i <;> cases b <;> simp⟩⟩

/-- Every rule about two plates can be made. -/
def Pairs (S : Kind → Prop) : Prop :=
  ∀ a b, Made S fun x : Bool → Bool => x false = a ∨ x true = b

/-- Every rule about three plates can be made. -/
def Triples (S : Kind → Prop) : Prop :=
  ∀ a b c, Made S fun x : Fin 3 → Bool => x 0 = a ∨ x 1 = b ∨ x 2 = c

theorem not_eq_iff {a b : Bool} : (!a) = b ↔ a = !b := by cases a <;> cases b <;> simp

/-- "At least one of these two" and "never both" give all rules about two plates. -/
theorem pairs_of_both (orr : Made S fun x : Bool → Bool => x false = true ∨ x true = true)
    (nand : Made S fun x : Bool → Bool => x false = false ∨ x true = false) : Pairs S := by
  have mixed : Made S fun x : Bool → Bool => x false = false ∨ x true = true := by
    refine (orr.turn false true (fun s _ => Or.inl (put_at _ _ _)) nand).congr fun s => ?_
    rw [put_at, put_ne s _ (by decide : true ≠ false), not_eq_iff]
    rfl
  have mixed' : Made S fun x : Bool → Bool => x false = true ∨ x true = false := by
    refine (orr.turn true true (fun s _ => Or.inr (put_at _ _ _)) nand).congr fun s => ?_
    rw [put_at, put_ne s _ (by decide : false ≠ true), not_eq_iff]
    rfl
  intro a b
  cases a <;> cases b
  · exact nand
  · exact mixed
  · exact mixed'
  · exact orr

/-- A rule about two different plates. -/
theorem Pairs.rule (two : Pairs S) {i j : I} (ij : i ≠ j) (a b : Bool) :
    Made S fun s : I → Bool => s i = a ∨ s j = b :=
  (two a b).attach (pairAt (.inl i) (.inl j)) (by
    intro c c' k h h'
    cases c <;> cases c' <;> simp [pairAt] at h h' <;> first
      | rfl
      | exact absurd (h.trans h'.symm) ij
      | exact absurd (h'.trans h.symm) ij)

/-- The plates `1` and `3` are never both in the position that they are named for, and one of the
three choices is met. The legal states form a path with four moves. -/
def Bridge (a b c : Bool) (x : Fin 3 → Bool) : Prop :=
  (x 0 = a ∨ x 1 = b ∨ x 2 = c) ∧ (x 0 = (!a) ∨ x 2 = (!c))

theorem fin_cases3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i
  | 0 => h0
  | 1 => h1
  | 2 => h2

theorem fin_cases4 {p : Fin 4 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ i, p i
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

theorem move3 {x y : Fin 3 → Bool} (m : OneMove x y) :
    (y 1 = x 1 ∧ y 2 = x 2) ∨ (y 0 = x 0 ∧ y 2 = x 2) ∨ (y 0 = x 0 ∧ y 1 = x 1) := by
  obtain ⟨i, _, o⟩ := m
  revert o
  refine fin_cases3 (p := fun i => (∀ j, j ≠ i → y j = x j) → _) ?_ ?_ ?_ i
  · intro o; exact Or.inl ⟨o 1 (by decide), o 2 (by decide)⟩
  · intro o; exact Or.inr (Or.inl ⟨o 0 (by decide), o 2 (by decide)⟩)
  · intro o; exact Or.inr (Or.inr ⟨o 0 (by decide), o 1 (by decide)⟩)

theorem move4 {x y : Fin 4 → Bool} (m : OneMove x y) :
    (y 1 = x 1 ∧ y 2 = x 2 ∧ y 3 = x 3) ∨ (y 0 = x 0 ∧ y 2 = x 2 ∧ y 3 = x 3) ∨
    (y 0 = x 0 ∧ y 1 = x 1 ∧ y 3 = x 3) ∨ (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2) := by
  obtain ⟨i, _, o⟩ := m
  revert o
  refine fin_cases4 (p := fun i => (∀ j, j ≠ i → y j = x j) → _) ?_ ?_ ?_ ?_ i
  · intro o; exact Or.inl ⟨o 1 (by decide), o 2 (by decide), o 3 (by decide)⟩
  · intro o; exact Or.inr (Or.inl ⟨o 0 (by decide), o 2 (by decide), o 3 (by decide)⟩)
  · intro o; exact Or.inr (Or.inr (Or.inl ⟨o 0 (by decide), o 1 (by decide), o 3 (by decide)⟩))
  · intro o; exact Or.inr (Or.inr (Or.inr ⟨o 0 (by decide), o 1 (by decide), o 2 (by decide)⟩))

/-- Three places. -/
def threeAt (p q r : J ⊕ Bool) : Fin 3 → J ⊕ Bool
  | 0 => p
  | 1 => q
  | 2 => r

theorem threeAt_inj {p q r : J} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : ∀ i i' j,
    threeAt (.inl p) (.inl q) (.inl r) i = .inl j → threeAt (.inl p) (.inl q) (.inl r) i' = .inl j →
      i = i' := by
  intro i i' j h h'
  have e : threeAt (.inl p) (.inl q) (.inl r) i = threeAt (.inl p) (.inl q) (.inl r) i' :=
    h.trans h'.symm
  revert e
  refine fin_cases3 (p := fun i => threeAt (.inl p) (.inl q) (.inl r) i = _ → i = i') ?_ ?_ ?_ i <;>
  refine fin_cases3 (p := fun i' => _ = threeAt (.inl p) (.inl q) (.inl r) i' → _ = i') ?_ ?_ ?_ i' <;>
  intro e <;> first
    | rfl
    | exact absurd (Sum.inl.inj e) pq
    | exact absurd (Sum.inl.inj e) pr
    | exact absurd (Sum.inl.inj e) qr
    | exact absurd (Sum.inl.inj e).symm pq
    | exact absurd (Sum.inl.inj e).symm pr
    | exact absurd (Sum.inl.inj e).symm qr

/-- Two bridges with a common middle plate `d`. -/
def TwoBridges (a c p q r s d : Bool) : Prop :=
  ((p = a ∨ d = true ∨ q = c) ∧ (p = (!a) ∨ q = (!c))) ∧
  ((r = a ∨ d = false ∨ s = c) ∧ (r = (!a) ∨ s = (!c)))

/-- What remains of two bridges when the middle plate is hidden. -/
def FourChoices (a c p q r s : Bool) : Prop :=
  (p = a ∨ q = c ∨ r = a ∨ s = c) ∧ (p = (!a) ∨ q = (!c)) ∧ (r = (!a) ∨ s = (!c))

/-- Two of the four plates are tied to one plate `r`. -/
def TiedChoices (a c p q r d e : Bool) : Prop :=
  FourChoices a c p d q e ∧ (r = true ∨ d = (!c)) ∧ (r = true ∨ e = (!c))

instance (a c p q r s d : Bool) : Decidable (TwoBridges a c p q r s d) := by
  unfold TwoBridges; infer_instance

instance (a c p q r s : Bool) : Decidable (FourChoices a c p q r s) := by
  unfold FourChoices; infer_instance

instance (a c p q r d e : Bool) : Decidable (TiedChoices a c p q r d e) := by
  unfold TiedChoices; infer_instance

theorem two_fit : ∀ a c p q r s d, TwoBridges a c p q r s d → FourChoices a c p q r s := by decide

theorem two_fill : ∀ a c p q r s, FourChoices a c p q r s → ∃ d, TwoBridges a c p q r s d := by
  decide

theorem two_shared : ∀ a c p q r s z,
    (FourChoices a c p q r s → FourChoices a c z q r s →
      ∃ d, TwoBridges a c p q r s d ∧ TwoBridges a c z q r s d) ∧
    (FourChoices a c p q r s → FourChoices a c p z r s →
      ∃ d, TwoBridges a c p q r s d ∧ TwoBridges a c p z r s d) ∧
    (FourChoices a c p q r s → FourChoices a c p q z s →
      ∃ d, TwoBridges a c p q r s d ∧ TwoBridges a c p q z s d) ∧
    (FourChoices a c p q r s → FourChoices a c p q r z →
      ∃ d, TwoBridges a c p q r s d ∧ TwoBridges a c p q r z d) := by decide

theorem tied_fit : ∀ a c p q r d e, TiedChoices a c p q r d e → p = a ∨ q = a ∨ r = true := by decide

theorem tied_fill : ∀ a c p q r : Bool, p = a ∨ q = a ∨ r = true →
    ∃ d e, TiedChoices a c p q r d e := by decide

theorem tied_corner : ∀ a c p q r d e, TiedChoices a c p q r d e → TiedChoices a c p q r (!d) (!e) →
    TiedChoices a c p q r d (!e) ∨ TiedChoices a c p q r (!d) e := by decide

theorem tied_shared1 : ∀ a c p q r z : Bool, p = a ∨ q = a ∨ r = true → z = a ∨ q = a ∨ r = true →
    ∃ d e, TiedChoices a c p q r d e ∧ TiedChoices a c z q r d e := by decide

theorem tied_shared2 : ∀ a c p q r z : Bool, p = a ∨ q = a ∨ r = true → p = a ∨ z = a ∨ r = true →
    ∃ d e, TiedChoices a c p q r d e ∧ TiedChoices a c p z r d e := by decide

theorem tied_shared3 : ∀ a c p q r z : Bool, p = a ∨ q = a ∨ r = true → p = a ∨ q = a ∨ z = true →
    ∃ d e, TiedChoices a c p q r d e ∧ TiedChoices a c p q z d e := by decide

/-- **A bridge and all rules about two plates give a rule about three plates.** Two bridges share
their middle plate, once as it is and once turned over. Then two of the outer plates are hidden. -/
theorem triple_of_bridge (two : Pairs S) {a b c : Bool} (m : Made S (Bridge a b c)) :
    Made S fun x : Fin 3 → Bool => x 0 = a ∨ x 1 = a ∨ x 2 = true := by
  have swapped : ∀ b', Made S (Bridge a b' c) := by
    have h := (m.turn 1 b (fun s h => ⟨Or.inr (Or.inl (put_at _ _ _)), by
      rw [put_ne s _ (by decide : (0 : Fin 3) ≠ 1), put_ne s _ (by decide : (2 : Fin 3) ≠ 1)]
      exact h.2⟩) (two _ _)).congr (L' := Bridge a (!b) c) (fun s => by
        unfold Bridge
        rw [put_at, put_ne s _ (by decide : (0 : Fin 3) ≠ 1),
          put_ne s _ (by decide : (2 : Fin 3) ≠ 1), not_eq_iff])
    intro b'
    by_cases e : b' = b
    · rw [e]; exact m
    · have e' : b' = !b := by revert e; cases b' <;> cases b <;> simp
      rw [e']; exact h
  -- Two bridges with a common middle plate.
  have four : Made S fun x : Fin 4 → Bool => FourChoices a c (x 0) (x 1) (x 2) (x 3) := by
    have m1 := (swapped true).attach (J := Fin 4 ⊕ Unit)
      (threeAt (.inl (.inl 0)) (.inl (.inr ())) (.inl (.inl 1)))
      (threeAt_inj (by simp) (by simp) (by simp))
    have m2 := (swapped false).attach (J := Fin 4 ⊕ Unit)
      (threeAt (.inl (.inl 2)) (.inl (.inr ())) (.inl (.inl 3)))
      (threeAt_inj (by simp) (by simp) (by simp))
    refine Made.hide_one (L := fun x d => TwoBridges a c (x 0) (x 1) (x 2) (x 3) d) (m1.and m2)
      (fun x d => two_fit _ _ _ _ _ _ _) (fun x => two_fill _ _ _ _ _ _) ?_
    intro x y hx hy m
    have hx' : FourChoices a c (x 0) (x 1) (x 2) (x 3) := hx
    have hy' : FourChoices a c (y 0) (y 1) (y 2) (y 3) := hy
    show ∃ d, TwoBridges a c (x 0) (x 1) (x 2) (x 3) d ∧ TwoBridges a c (y 0) (y 1) (y 2) (y 3) d
    rcases move4 m with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      rw [e1, e2, e3] at hy' ⊢
    · exact (two_shared _ _ _ _ _ _ _).1 hx' hy'
    · exact (two_shared _ _ _ _ _ _ _).2.1 hx' hy'
    · exact (two_shared _ _ _ _ _ _ _).2.2.1 hx' hy'
    · exact (two_shared _ _ _ _ _ _ _).2.2.2 hx' hy'
  have m1 := four.attach (J := Fin 3 ⊕ Bool) (fun i => match i with
      | 0 => .inl (.inl 0) | 1 => .inl (.inr false) | 2 => .inl (.inl 1) | 3 => .inl (.inr true))
    (by
      intro i i' j h h'
      have e := h.trans h'.symm
      revert e
      clear h h' j
      revert i i'
      decide)
  have m2 := two.rule (I := Fin 3 ⊕ Bool) (i := .inl 2) (j := .inr false) (by simp) true (!c)
  have m3 := two.rule (I := Fin 3 ⊕ Bool) (i := .inl 2) (j := .inr true) (by simp) true (!c)
  refine Made.hide_two (L := fun x d e => TiedChoices a c (x 0) (x 1) (x 2) d e)
    (m1.and (m2.and m3)) (fun x d e => tied_fit _ _ _ _ _ _ _) (fun x => tied_fill _ _ _ _ _)
    (fun x d e => tied_corner _ _ _ _ _ _ _) ?_
  intro x y hx hy m
  show ∃ d e, TiedChoices a c (x 0) (x 1) (x 2) d e ∧ TiedChoices a c (y 0) (y 1) (y 2) d e
  rcases move3 m with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hy ⊢
  · exact tied_shared1 _ _ _ _ _ _ hx hy
  · exact tied_shared2 _ _ _ _ _ _ hx hy
  · exact tied_shared3 _ _ _ _ _ _ hx hy

end RodKindsAll
