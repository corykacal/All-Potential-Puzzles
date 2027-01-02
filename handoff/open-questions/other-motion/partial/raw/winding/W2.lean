-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import W1
namespace WindingString
open Motion

variable {G : Maze} {o : G.Place} {S : Supply}

/-! ### What a lamp shows -/

/-- Only the changes of the look are counted, so looks that change together count alike. -/
theorem relook {P Q St : Type} {step : St → St → Prop} {f : St → P} {g : St → Q}
    (same : ∀ a b, step a b → (f b = f a ↔ g b = g a)) {s t : St} {k : Nat}
    (p : (⟨St, step, f⟩ : Mech P).Play s k t) : (⟨St, step, g⟩ : Mech Q).Play s k t := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih h ((same _ _ h).1 e)
  | turn _ h e ih => exact .turn ih h fun x => e ((same _ _ h).2 x)

/-- No corridor comes back to its own start, and no two corridors join the same two places. -/
structure Maze.Simple (G : Maze) : Prop where
  leaves : ∀ e, G.src e ≠ G.dst e
  single : ∀ e f, G.src e = G.src f → G.dst e = G.dst f → e = f

/-- The place of the walker, and whether the thread is free. It is free when it can be pulled out
completely. -/
noncomputable def lamp (G : Maze) (o : G.Place) (S : Supply) : Mech (G.Place × Prop) where
  State := Lay G o S
  step v w := Moves v.1 w.1
  look s := (stand o s.1, pull s.1 = [])

theorem move_stand (simple : G.Simple) {v w : Tight G o S} (m : (unfolding G o S).move v w) :
    stand o w.1 ≠ stand o v.1 := by
  rcases m with ⟨e, h⟩ | ⟨e, h⟩
  · have l := w.2.1
    rw [h] at l ⊢
    exact fun x => simple.leaves e (l.1.trans x.symm)
  · have l := v.2.1
    rw [h] at l ⊢
    exact fun x => simple.leaves e (l.1.trans x)

theorem stand_tight (s : Lay G o S) : stand o (tight s).1 = stand o s.1 := (pull_lies s.2.1).2

theorem looks_together (simple : G.Simple) {a b : Lay G o S} (h : Moves a.1 b.1) :
    tight b = tight a ↔ (stand o b.1, pull b.1 = []) = (stand o a.1, pull a.1 = []) := by
  constructor
  · intro e
    have e' : pull b.1 = pull a.1 := congrArg Subtype.val e
    rw [← stand_tight a, ← stand_tight b, e, e']
  · intro e
    rcases step_look h with h | m
    · exact h.2
    · refine absurd ?_ (move_stand simple m)
      rw [stand_tight, stand_tight]; exact (Prod.mk.inj e).1

theorem lamp_play (simple : G.Simple) {s t : Lay G o S} {k : Nat} :
    (lamp G o S).Play s k t ↔ (thread G o S).Play s k t :=
  ⟨relook (f := (lamp G o S).look) (g := (thread G o S).look)
      fun _ _ h => (looks_together simple h).symm,
    relook (f := (thread G o S).look) (g := (lamp G o S).look)
      fun _ _ h => looks_together simple h⟩

theorem play_route {s t : Lay G o S} {k : Nat} (p : (thread G o S).Play s k t) :
    (unfolding G o S).Route (tight s) k (tight t) :=
  ((thread_is_unfolding G o S).same s k _).1 ⟨t, p, rfl⟩

theorem route_play {s : Lay G o S} {q : Tight G o S} {k : Nat}
    (r : (unfolding G o S).Route (tight s) k q) : ∃ t, (thread G o S).Play s k t ∧ tight t = q :=
  ((thread_is_unfolding G o S).same s k q).2 r

theorem match_length (simple : G.Simple) {rel} (m : Match (lamp G o S) (lamp G o S) rel)
    {s t : Lay G o S} (r : rel s t) : (pull t.1).length ≤ (pull s.1).length := by
  obtain ⟨s', p, e⟩ := route_play (s := s) (price_from_home (tight s)).2.1
  obtain ⟨t', q, r'⟩ := m.forth r ((lamp_play simple).2 p)
  have l : (pull t'.1 = []) = (pull s'.1 = []) := (Prod.mk.inj (m.look r')).2
  have e' : pull s'.1 = [] := congrArg Subtype.val e
  have f : pull t'.1 = [] := by rw [l]; exact e'
  have q := play_route ((lamp_play simple).1 q)
  rw [show tight t' = home G o S from Subtype.ext f] at q
  exact (price_from_home (tight t)).2.2 _ q

/-- **The lamp gives everything away.** We see only where the walker stands and whether the thread is
free. Still two states that no play can tell apart have the same taut thread. -/
theorem lamp_tells_all (simple : G.Simple) {s t : Lay G o S} (tw : Twins (lamp G o S) s t) :
    tight s = tight t := by
  obtain ⟨rel, m, r⟩ := tw
  have main : ∀ n (s t : Lay G o S), (pull s.1).length = n → rel s t → pull s.1 = pull t.1 := by
    intro n
    induction n with
    | zero =>
      intro s t h r
      have := match_length simple m r
      rw [List.length_eq_zero.1 h]
      exact (List.length_eq_zero.1 (by omega)).symm
    | succ n ih =>
      intro s t h r
      have a := match_length simple m r
      have b := match_length simple m.symm r
      cases hs : pull s.1 with
      | nil => rw [hs] at h; cases h
      | cons e w =>
        have ts : (tight s).1 = [e] ++ w := hs
        obtain ⟨l, tt, ft⟩ := (tight s).2
        rw [ts] at l tt ft
        let c : Tight G o S := ⟨w, l.2, tt.tail, S.less (Nat.le_succ _) ft⟩
        obtain ⟨s', p, e1⟩ := route_play (unwind [e] (s := tight s) (c := c) ts)
        obtain ⟨t', q, r'⟩ := m.forth r ((lamp_play simple).2 p)
        have hs' : pull s'.1 = w := congrArg Subtype.val e1
        have w' : pull t'.1 = w := by
          rw [← hs', ih s' t' (by rw [hs']; rw [hs] at h; exact Nat.succ.inj h) r']
        have q := play_route ((lamp_play simple).1 q)
        cases q with
        | move z m' =>
          cases z
          have st : stand o t.1 = stand o s.1 := (Prod.mk.inj (m.look r)).1
          have ps := (pull_lies s.2.1).2
          have pt := (pull_lies t.2.1).2
          rcases m' with ⟨f, x⟩ | ⟨f, x⟩
          · have x : pull t'.1 = f :: pull t.1 := x
            rw [w'] at x
            rw [hs] at b
            rw [x] at b
            simp only [List.length_cons] at b; omega
          · have x : pull t.1 = f :: pull t'.1 := x
            rw [w'] at x
            have lt := (pull_lies t.2.1).1
            rw [x] at lt pt
            rw [hs] at ps
            rw [x, simple.single e f (l.1.trans lt.1.symm) (ps.trans (st.symm.trans pt.symm))]
  exact Subtype.ext (main _ s t rfl r)

/-! ### Counting states -/

theorem fits_in {α β : Type} (f : α → β) : ∀ (l : List α) (m : List β), l.Nodup →
    (∀ a b, f a = f b → a = b) → (∀ a ∈ l, f a ∈ m) → l.length ≤ m.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, m, nd, inj, sub => by
    obtain ⟨s, t, e⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    have nd := List.nodup_cons.1 nd
    have := fits_in f l (s ++ t) nd.2 inj (by
      intro b hb
      have h := sub b (List.mem_cons_of_mem _ hb)
      rw [e] at h
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with h | h
        · exact absurd hb (by rw [inj _ _ h]; exact nd.1)
        · exact List.mem_append_right _ h)
    rw [e]
    simp only [List.length_append, List.length_cons] at this ⊢; omega

/-- A mechanism that plays like another one needs a state for each of its states that differ. -/
theorem states_needed {P : Type} {M F : Mech P} (fin : Listed F.State) (h : Alike M F)
    {α : Type} (f : α → M.State) (apart : ∀ a b, Twins M (f a) (f b) → a = b)
    (l : List α) (nd : l.Nodup) : l.length ≤ size F.State := by
  obtain ⟨rel, m, left, _⟩ := h
  refine fits_in (fun a => (left (f a)).choose) l _ nd ?_ fun a _ => fin.complete _
  intro a b e
  have e : (left (f a)).choose = (left (f b)).choose := e
  refine apart a b ⟨_, m.trans m.symm, (left (f a)).choose, (left (f a)).choose_spec, ?_⟩
  rw [e]; exact (left (f b)).choose_spec

/-- The lamp on the taut threads alone. -/
def tightLamp (G : Maze) (o : G.Place) (S : Supply) : Mech (G.Place × Prop) where
  State := Tight G o S
  step := (unfolding G o S).move
  look t := (stand o t.1, t.1 = [])

theorem tightLamp_play (simple : G.Simple) {s t : Tight G o S} {k : Nat} :
    (tightLamp G o S).Play s k t ↔ (unfolding G o S).Route s k t := by
  have same : ∀ a b : Tight G o S, (unfolding G o S).move a b →
      (id b = id a ↔ (stand o b.1, b.1 = []) = (stand o a.1, a.1 = [])) := fun a b m =>
    ⟨fun e => by rw [show b = a from e], fun e => absurd (Prod.mk.inj e).1 (move_stand simple m)⟩
  rw [← Puzzle.play_iff]
  exact ⟨relook fun a b h => (same a b h).symm, relook same⟩

theorem lamp_alike (simple : G.Simple) : Alike (lamp G o S) (tightLamp G o S) := by
  refine ⟨fun s t => t = tight s, ⟨?_, ?_, ?_⟩, fun s => ⟨_, rfl⟩,
    fun t => ⟨asLay t, (tight_asLay t).symm⟩⟩
  · intro s t r
    subst r
    show (stand o (tight s).1, pull s.1 = []) = (stand o s.1, pull s.1 = [])
    rw [stand_tight]
  · intro s t k s' r p
    subst r
    exact ⟨_, (tightLamp_play simple).2 (play_route ((lamp_play simple).1 p)), rfl⟩
  · intro s t k t' r p
    subst r
    obtain ⟨s', q, e⟩ := route_play ((tightLamp_play simple).1 p)
    exact ⟨s', (lamp_play simple).2 q, e.symm⟩

/-- A list of walks with exactly the taut threads in it. -/
def Lists (G : Maze) (o : G.Place) (S : Supply) (l : List (List G.Way)) : Prop :=
  ∀ w, w ∈ l ↔ Lies o w ∧ Taut w ∧ S.fits w.length

def listed {l : List (List G.Way)} (h : Lists G o S l) : Listed (Tight G o S) :=
  ⟨l.pmap (fun w h => ⟨w, h⟩) fun w m => (h w).1 m, fun t =>
    List.mem_pmap.2 ⟨t.1, (h _).2 t.2, rfl⟩⟩

theorem listed_size {l : List (List G.Way)} (h : Lists G o S l) :
    @size (Tight G o S) (listed h) = l.length := List.length_pmap

theorem listed_nodup {l : List (List G.Way)} (h : Lists G o S l) (nd : l.Nodup) :
    (listed h).all.Nodup := by
  show (l.pmap _ _).Nodup
  unfold List.Nodup
  rw [List.pairwise_pmap]
  exact nd.imp fun ne _ _ e => ne (congrArg Subtype.val e)

/-- **No mechanism does it with fewer states than there are taut threads, and that many are
enough.** -/
theorem fewest_states (simple : G.Simple) {l : List (List G.Way)} (h : Lists G o S l)
    (nd : l.Nodup) :
    (∃ (F : Mech (G.Place × Prop)) (fin : Listed F.State), @size _ fin = l.length ∧
      Alike (lamp G o S) F) ∧
    ∀ (F : Mech (G.Place × Prop)) (fin : Listed F.State), Alike (lamp G o S) F →
      l.length ≤ @size _ fin := by
  refine ⟨⟨tightLamp G o S, listed h, listed_size h, lamp_alike simple⟩, fun F fin a => ?_⟩
  rw [← listed_size h]
  exact states_needed fin a asLay (fun a b t => by
    have := lamp_tells_all simple t
    rwa [tight_asLay, tight_asLay] at this) _ (listed_nodup h nd)

/-! ### Mazes with and without a loop -/

/-- There is a loop that the walker can reach. A taut walk goes around it, so it comes back to a
place where it has been without turning back on the way. -/
def Loop (G : Maze) (o : G.Place) : Prop :=
  ∃ a b : List G.Way, a ≠ [] ∧ Lies o (a ++ b) ∧ Taut (a ++ b) ∧ stand o (a ++ b) = stand o b

theorem repeats {α : Type} : ∀ w : List α, ¬ w.Nodup → ∃ x e a b, w = x ++ (e :: a ++ e :: b)
  | [], h => absurd List.nodup_nil h
  | e :: w, h => by
    by_cases m : e ∈ w
    · obtain ⟨a, b, r⟩ := List.append_of_mem m
      exact ⟨[], e, a, b, by rw [r]; rfl⟩
    · obtain ⟨x, f, a, b, r⟩ := repeats w fun n => h (List.nodup_cons.2 ⟨m, n⟩)
      exact ⟨e :: x, f, a, b, by rw [r]; rfl⟩

/-- All walks of at most `n` ways from a list. -/
def words {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: l.bind fun e => (words l n).map (e :: ·)

theorem mem_words {α : Type} {l : List α} (all : ∀ a, a ∈ l) : ∀ (n : Nat) (w : List α),
    w.length ≤ n → w ∈ words l n
  | 0, [], _ => List.mem_cons_self _ _
  | _ + 1, [], _ => List.mem_cons_self _ _
  | n + 1, e :: w, h => List.mem_cons_of_mem _ (List.mem_bind.2 ⟨e, all e,
      List.mem_map.2 ⟨w, mem_words all n w (Nat.le_of_succ_le_succ h), rfl⟩⟩)

open Classical in
theorem finite_if_short (ways : Listed G.Way) {n : Nat}
    (short : ∀ t : Tight G o S, t.1.length ≤ n) : ∃ l, Lists G o S l :=
  ⟨(words ways.all n).filter fun w => decide (Lies o w ∧ Taut w ∧ S.fits w.length), fun w => by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨mem_words ways.complete n w (short ⟨w, h⟩), h⟩⟩⟩

theorem small_of_lists (simple : G.Simple) {l} (h : Lists G o S l) : (lamp G o S).Small :=
  ⟨tightLamp G o S, ⟨listed h⟩, lamp_alike simple⟩

theorem taut_join : ∀ {p : List G.Way} {y x : G.Way} {q : List G.Way}, Taut (p ++ [y]) →
    Taut (x :: q) → y ≠ G.back x → Taut (p ++ y :: x :: q)
  | [], _, _, _, _, t, ne => ⟨ne, t⟩
  | [_], _, _, _, t, t', ne => ⟨t.1, ne, t'⟩
  | _ :: f :: p, _, _, _, t, t', ne => ⟨t.1, taut_join (p := f :: p) t.2 t' ne⟩

theorem taut_glue {x : List G.Way} {e : G.Way} {y z : List G.Way} (h : Taut (x ++ e :: y))
    (h' : Taut (e :: z)) : Taut (x ++ e :: z) := by
  induction x with
  | nil => exact h'
  | cons f x ih =>
    cases x with
    | nil => exact ⟨h.1, h'⟩
    | cons g x => exact ⟨h.1, ih h.2⟩

theorem taut_take : ∀ {u v : List G.Way}, Taut (u ++ v) → Taut u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: f :: u, _, t => ⟨t.1, taut_take (u := f :: u) t.2⟩

/-- A loop can be chosen so that it can be walked twice in a row without turning back. -/
theorem round : ∀ (n : Nat) (a b : List G.Way), a.length = n → a ≠ [] → Lies o (a ++ b) →
    Taut (a ++ b) → stand o (a ++ b) = stand o b →
    ∃ e a b, Lies o (e :: a ++ b) ∧ Taut (e :: a ++ (e :: a ++ b)) ∧ stand o b = G.dst e := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b len ne l t s
    cases a with
    | nil => exact absurd rfl ne
    | cons x a =>
      rcases List.eq_nil_or_concat a with r | ⟨m, y, r⟩
      · subst r
        exact ⟨x, [], b, l, ⟨fun h => G.back_ne x h.symm, t⟩, s.symm⟩
      · rw [List.concat_eq_append] at r
        subst r
        by_cases c : x = G.back y
        · have ne' : m ≠ [] := by
            intro h; subst h; exact t.1 c
          have as : x :: (m ++ [y]) ++ b = x :: (m ++ y :: b) := by simp
          rw [as] at l t
          refine ih m.length (by rw [← len]; simp; omega) m (y :: b) rfl ne' l.2 t.tail ?_
          rw [← l.1, c, G.src_back]; rfl
        · refine ⟨x, m ++ [y], b, l, ?_, s.symm⟩
          have := taut_join (p := x :: m) (y := y) (x := x) (q := m ++ [y] ++ b)
            (taut_take (v := b) (by simpa using t)) (by simpa using t)
            (fun h => c (by rw [h, G.back_back]))
          simpa using this

def laps (e : G.Way) (a b : List G.Way) : Nat → List G.Way
  | 0 => e :: a ++ b
  | n + 1 => e :: a ++ laps e a b n

theorem lies_glue : ∀ {u v w : List G.Way}, Lies o (u ++ v) → Lies o w → stand o w = stand o v →
    Lies o (u ++ w)
  | [], _, _, _, l, _ => l
  | [_], _, _, l, l', s => ⟨l.1.trans s.symm, l'⟩
  | _ :: f :: u, _, _, l, l', s => ⟨l.1, lies_glue (u := f :: u) l.2 l' s⟩

theorem laps_good {e : G.Way} {a b : List G.Way} (l : Lies o (e :: a ++ b))
    (t : Taut (e :: a ++ (e :: a ++ b))) (s : stand o b = G.dst e) : ∀ n,
    (∃ z, laps e a b n = e :: z) ∧ Lies o (laps e a b n) ∧ Taut (laps e a b n) ∧
      n ≤ (laps e a b n).length
  | 0 => ⟨⟨_, rfl⟩, l, taut_drop t, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨⟨z, h⟩, l', t', le⟩ := laps_good l t s n
    refine ⟨⟨_, rfl⟩, lies_glue (v := b) l l' (by rw [h]; exact s.symm), ?_, ?_⟩
    · show Taut (e :: a ++ laps e a b n)
      rw [h] at t' ⊢
      exact taut_glue (x := e :: a) (y := a ++ b) t t'
    · show n + 1 ≤ (e :: a ++ laps e a b n).length
      simp only [List.length_append, List.length_cons]; omega

theorem laps_grow (e : G.Way) (a b : List G.Way) {i j : Nat} (h : i < j) :
    (laps e a b i).length < (laps e a b j).length := by
  have one : ∀ n, (laps e a b n).length < (laps e a b (n + 1)).length := fun n => by
    show _ < (e :: a ++ laps e a b n).length
    simp only [List.length_append, List.length_cons]; omega
  induction h with
  | refl => exact one i
  | step _ ih => exact Nat.lt_trans ih (one _)

/-- **A thread adds something exactly when the maze has a loop.** Take a maze with finitely many
corridors and a thread that never runs out. We see the place of the walker and whether the thread is
free. Without a loop finitely many states do the same. With a loop no finite mechanism does. -/
theorem nothing_iff_no_loop (simple : G.Simple) (ways : Listed G.Way) :
    (lamp G o endless).Small ↔ ¬ Loop G o := by
  constructor
  · intro small ⟨a, b, ne, l, t, s⟩
    obtain ⟨e, a, b, l, t, s⟩ := round _ a b rfl ne l t s
    have good := laps_good l t s
    let f : Nat → Tight G o endless := fun n => ⟨laps e a b n, (good n).2.1, (good n).2.2.1, trivial⟩
    obtain ⟨i, j, lt, tw⟩ := small.twins fun n => asLay (f n)
    have := lamp_tells_all simple tw
    rw [tight_asLay, tight_asLay] at this
    have := congrArg (fun t => t.1.length) this
    exact absurd this (Nat.ne_of_lt (laps_grow e a b lt))
  · intro no
    obtain ⟨l, h⟩ := finite_if_short (o := o) (S := endless) ways (n := ways.all.length) (by
      intro t
      by_cases nd : t.1.Nodup
      · exact fits_in id _ _ nd (fun _ _ h => h) fun a _ => ways.complete a
      · obtain ⟨x, e, a, b, h⟩ := repeats _ nd
        have l := t.2.1
        have tt := t.2.2.1
        rw [h] at l tt
        exact absurd ⟨e :: a, e :: b, by simp, lies_drop l, taut_drop tt, rfl⟩ no)
    exact small_of_lists simple h

/-- A thread of bounded length is always a finite mechanism. -/
theorem short_is_small (simple : G.Simple) (ways : Listed G.Way) (L : Nat) :
    (lamp G o (upTo L)).Small := by
  obtain ⟨l, h⟩ := finite_if_short (o := o) (S := upTo L) ways (n := L) fun t => t.2.2.2
  exact small_of_lists simple h

/-! ### Exact numbers -/

/-- `out p` lists the `d+1` ways that leave from `p`, each once. -/
structure Regular (G : Maze) (d : Nat) where
  out : G.Place → List G.Way
  nodup : ∀ p, (out p).Nodup
  mem : ∀ p e, e ∈ out p ↔ G.src e = p
  length : ∀ p, (out p).length = d + 1

open Classical in
/-- The ways on which the walk `w` can go on without turning back. -/
noncomputable def Regular.on {d} (R : Regular G d) (o : G.Place) (w : List G.Way) : List G.Way :=
  (R.out (stand o w)).filter fun e => decide (Taut (e :: w))

/-- The taut walks with exactly `n` ways. -/
noncomputable def Regular.level {d} (R : Regular G d) (o : G.Place) : Nat → List (List G.Way)
  | 0 => [[]]
  | n + 1 => (R.level o n).bind fun w => (R.on o w).map (· :: w)

open Classical in
theorem Regular.mem_level {d} (R : Regular G d) : ∀ (n : Nat) (w : List G.Way),
    w ∈ R.level o n ↔ Lies o w ∧ Taut w ∧ w.length = n
  | 0, w => by
    rw [Regular.level, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨trivial, trivial, rfl⟩, fun h => List.length_eq_zero.1 h.2.2⟩
  | n + 1, w => by
    rw [Regular.level, List.mem_bind]
    constructor
    · intro ⟨v, hv, h⟩
      obtain ⟨e, he, r⟩ := List.mem_map.1 h
      obtain ⟨a, _, c⟩ := (R.mem_level n v).1 hv
      have he := List.mem_filter.1 he
      subst r
      exact ⟨⟨(R.mem _ _).1 he.1, a⟩, of_decide_eq_true he.2, by rw [List.length_cons, c]⟩
    · intro ⟨a, b, c⟩
      cases w with
      | nil => cases c
      | cons e v =>
        exact ⟨v, (R.mem_level n v).2 ⟨a.2, b.tail, Nat.succ.inj c⟩, List.mem_map.2
          ⟨e, List.mem_filter.2 ⟨(R.mem _ _).2 a.1, decide_eq_true b⟩, rfl⟩⟩

theorem nodup_join {α : Type} {l m : List α} (a : l.Nodup) (b : m.Nodup)
    (c : ∀ x, x ∈ l → x ∈ m → False) : (l ++ m).Nodup :=
  List.pairwise_append.2 ⟨a, b, fun x hx _ hy e => c x hx (by rw [e]; exact hy)⟩

theorem nodup_bind {α β : Type} (g : α → List β) (r : β → α) : ∀ l : List α, l.Nodup →
    (∀ a ∈ l, (g a).Nodup) → (∀ a ∈ l, ∀ b ∈ g a, r b = a) → (l.bind g).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: l, nd, each, back => by
    have nd := List.nodup_cons.1 nd
    rw [List.bind_cons]
    refine nodup_join (each a (List.mem_cons_self _ _)) (nodup_bind g r l nd.2
      (fun b h => each b (List.mem_cons_of_mem _ h)) (fun b h => back b (List.mem_cons_of_mem _ h)))
      ?_
    intro b h h'
    obtain ⟨c, hc, h'⟩ := List.mem_bind.1 h'
    have x := back a (List.mem_cons_self _ _) b h
    have y := back c (List.mem_cons_of_mem _ hc) b h'
    exact nd.1 (by rw [← x, y]; exact hc)

theorem Regular.level_nodup {d} (R : Regular G d) : ∀ n, (R.level o n).Nodup
  | 0 => by simp [Regular.level]
  | n + 1 => by
    refine nodup_bind _ List.tail _ (R.level_nodup n) ?_ ?_
    · intro w _
      unfold List.Nodup
      rw [List.pairwise_map]
      exact ((R.nodup _).sublist (List.filter_sublist _)).imp fun ne h => ne (List.cons.inj h).1
    · intro w _ v h
      obtain ⟨e, _, r⟩ := List.mem_map.1 h
      rw [← r]; rfl

theorem bind_length {α β : Type} (g : α → List β) (n : Nat) : ∀ l : List α,
    (∀ a ∈ l, (g a).length = n) → (l.bind g).length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.bind_cons, List.length_append, h a (List.mem_cons_self _ _),
      bind_length g n l fun b m => h b (List.mem_cons_of_mem _ m), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem filter_one {α : Type} (x : α) [∀ e, Decidable (e ≠ x)] : ∀ l : List α, l.Nodup → x ∈ l →
    (l.filter fun e => decide (e ≠ x)).length + 1 = l.length
  | [], _, h => absurd h (List.not_mem_nil _)
  | a :: l, nd, h => by
    have nd := List.nodup_cons.1 nd
    by_cases e : a = x
    · subst e
      have all : l.filter (fun e => decide (e ≠ a)) = l := List.filter_eq_self.2 fun b hb =>
        decide_eq_true fun h => nd.1 (by rw [← h]; exact hb)
      rw [List.filter_cons_of_neg (by simp), all, List.length_cons]
    · rw [List.filter_cons_of_pos (by simp [e]), List.length_cons,
        filter_one x l nd.2 ((List.mem_cons.1 h).resolve_left fun h => e h.symm), List.length_cons]

open Classical in
theorem Regular.level_length {d} (R : Regular G d) : ∀ n,
    (R.level o (n + 1)).length = (d + 1) * d ^ n
  | 0 => by
    rw [Regular.level, bind_length _ (d + 1)]
    · simp [Regular.level]
    · intro w h
      have : w = [] := List.mem_singleton.1 h
      subst this
      rw [List.length_map, Regular.on, List.filter_eq_self.2, R.length]
      intro e _; exact decide_eq_true trivial
  | n + 1 => by
    rw [Regular.level, bind_length _ d, R.level_length n, Nat.pow_succ, Nat.mul_assoc]
    intro w h
    obtain ⟨l, t, len⟩ := (R.mem_level _ _).1 h
    cases w with
    | nil => cases len
    | cons f w =>
      have eq : R.on o (f :: w) = (R.out (G.dst f)).filter fun e => decide (e ≠ G.back f) := by
        unfold Regular.on
        congr 1
        funext e
        exact decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, t⟩⟩
      have := filter_one (G.back f) _ (R.nodup (G.dst f)) ((R.mem _ _).2 (G.src_back f))
      rw [R.length] at this
      rw [List.length_map, eq]; omega

/-- The number of taut threads of length at most `L` where `d+1` ways leave from every place. -/
def count (d : Nat) : Nat → Nat
  | 0 => 1
  | L + 1 => count d L + (d + 1) * d ^ L

theorem count_closed (d : Nat) : ∀ L, d * count (d + 1) L + 2 = (d + 2) * (d + 1) ^ L
  | 0 => by simp [count]
  | L + 1 => by
    have ih := count_closed d L
    rw [count, Nat.mul_add, Nat.pow_succ]
    have : (d + 2) * ((d + 1) ^ L * (d + 1)) = (d + 2) * (d + 1) ^ L +
        d * ((d + 1 + 1) * (d + 1) ^ L) := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm d]
    omega

theorem count_ring : ∀ L, count 1 L = 2 * L + 1
  | 0 => rfl
  | L + 1 => by rw [count, count_ring L, Nat.one_pow]; omega

theorem Regular.lists {d} (R : Regular G d) (o : G.Place) : ∀ L,
    ∃ l, Lists G o (upTo L) l ∧ l.Nodup ∧ l.length = count d L
  | 0 => ⟨R.level o 0, fun w => by
      rw [R.mem_level]; exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h => Nat.le_of_eq h, fun h => Nat.le_zero.1 h⟩, R.level_nodup 0, rfl⟩
  | L + 1 => by
    obtain ⟨l, h, nd, len⟩ := R.lists o L
    refine ⟨l ++ R.level o (L + 1), fun w => ?_, nodup_join nd (R.level_nodup _) ?_, ?_⟩
    · rw [List.mem_append, h, R.mem_level, ← and_or_left, ← and_or_left]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h => h.elim (fun h => Nat.le_succ_of_le h) fun h => Nat.le_of_eq h,
          fun h => (Nat.lt_or_eq_of_le h).imp Nat.le_of_lt_succ id⟩
    · intro w a b
      have a : w.length ≤ L := ((h w).1 a).2.2
      have b := ((R.mem_level _ _).1 b).2.2
      omega
    · rw [List.length_append, len, R.level_length, count]

/-- **The exact size of a thread.** Let `d+1` ways leave from every place, and let the thread reach
`L` corridors far. Then `count d L` states do the same as the thread, and no mechanism with fewer
states does. The number is 2L+1 on a ring, and otherwise it grows like `d ^ L`. -/
theorem thread_size {d} (simple : G.Simple) (R : Regular G d) (L : Nat) :
    (∃ (F : Mech (G.Place × Prop)) (fin : Listed F.State), @size _ fin = count d L ∧
      Alike (lamp G o (upTo L)) F) ∧
    ∀ (F : Mech (G.Place × Prop)) (fin : Listed F.State), Alike (lamp G o (upTo L)) F →
      count d L ≤ @size _ fin := by
  obtain ⟨l, h, nd, len⟩ := R.lists o L
  rw [← len]
  exact fewest_states simple h nd

end WindingString
