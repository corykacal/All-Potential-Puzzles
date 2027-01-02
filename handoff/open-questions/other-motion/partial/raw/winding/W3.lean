-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import W2
namespace WindingString
open Motion

variable {G : Maze} {o : G.Place} {S : Supply}

/-! ### Mazes to play with -/

/-- The maze of a puzzle whose moves can all be reversed. -/
def mazeOf {P : Type} (Z : Puzzle P) (rev : ∀ p q, Z.move p q → Z.move q p) : Maze where
  Place := P
  Way := {e : P × P // Z.move e.1 e.2}
  src e := e.1.1
  dst e := e.1.2
  back e := ⟨(e.1.2, e.1.1), rev _ _ e.2⟩
  back_back _ := rfl
  src_back _ := rfl
  back_ne e h := by
    have h : e.1.2 = e.1.1 := congrArg (fun x => x.1.1) h
    exact Z.changes e.1.1 (by have := e.2; rwa [h] at this)

theorem mazeOf_simple {P : Type} (Z : Puzzle P) (rev : ∀ p q, Z.move p q → Z.move q p) :
    (mazeOf Z rev).Simple where
  leaves e h := by
    have h : e.1.1 = e.1.2 := h
    exact Z.changes e.1.1 (by have := e.2; rwa [← h] at this)
  single _ _ a b := Subtype.ext (Prod.ext a b)

/-- `n` places, each joined to all others. For `n = 3` this is a ring of three places around one
post. -/
def allJoined (n : Nat) : Maze := mazeOf (P := Fin n) ⟨(· ≠ ·), fun _ h => h rfl⟩ fun _ _ h => h.symm

def fins (n : Nat) : List (Fin n) := (List.range n).pmap Fin.mk fun _ h => List.mem_range.1 h

theorem mem_fins {n : Nat} (i : Fin n) : i ∈ fins n :=
  List.mem_pmap.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩

theorem fins_nodup (n : Nat) : (fins n).Nodup := by
  unfold fins List.Nodup
  rw [List.pairwise_pmap]
  exact (List.nodup_range n).imp fun ne _ _ e => ne (congrArg Fin.val e)

theorem fins_length (n : Nat) : (fins n).length = n := by
  rw [fins, List.length_pmap, List.length_range]

/-- All places but one. -/
def others {n : Nat} (p : Fin n) : List (Fin n) := (fins n).filter fun q => decide (q ≠ p)

theorem mem_others {n : Nat} {p q : Fin n} : q ∈ others p ↔ q ≠ p := by
  rw [others, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_fins _, h⟩⟩

theorem others_length {n : Nat} (p : Fin (n + 1)) : (others p).length = n := by
  have := filter_one p _ (fins_nodup (n + 1)) (mem_fins p)
  rw [fins_length] at this
  exact Nat.succ.inj this

def allJoined_regular (d : Nat) : Regular (allJoined (d + 2)) d where
  out p := (others p).pmap (fun q (h : p ≠ q) => ⟨(p, q), h⟩) fun _ h => (mem_others.1 h).symm
  nodup p := by
    unfold List.Nodup
    rw [List.pairwise_pmap]
    exact ((fins_nodup _).sublist (List.filter_sublist _)).imp fun ne _ _ e =>
      ne (congrArg (fun x => x.1.2) e)
  mem p e := by
    rw [List.mem_pmap]
    constructor
    · intro ⟨_, _, h⟩; rw [← h]; rfl
    · intro h
      subst h
      exact ⟨e.1.2, mem_others.2 fun x => e.2 x.symm, rfl⟩
  length p := by rw [List.length_pmap]; exact others_length p

/-- **One post.** A walker goes around a post past three marks, tied to a thread that reaches `L`
marks far. It takes exactly `2 L + 1` states, so an endless thread around one post counts turns. -/
theorem one_post (o : (allJoined 3).Place) (L : Nat) :
    (∃ (F : Mech ((allJoined 3).Place × Prop)) (fin : Listed F.State),
      @size _ fin = 2 * L + 1 ∧ Alike (lamp (allJoined 3) o (upTo L)) F) ∧
    ∀ (F : Mech ((allJoined 3).Place × Prop)) (fin : Listed F.State),
      Alike (lamp (allJoined 3) o (upTo L)) F → 2 * L + 1 ≤ @size _ fin := by
  have := thread_size (o := o) (mazeOf_simple _ _) (allJoined_regular 1) L
  rwa [count_ring] at this

/-- `n` posts. All turns start and end at one place, and each post can be passed around in two
senses. The taut threads are the vertices of the tree with `2 n` branches at every vertex. -/
def posts (n : Nat) : Maze where
  Place := Unit
  Way := Fin n × Bool
  src _ := ()
  dst _ := ()
  back e := (e.1, !e.2)
  back_back e := by simp
  src_back _ := rfl
  back_ne e h := by
    have := congrArg Prod.snd h
    cases hb : e.2 <;> simp [hb] at this

def posts_regular (n : Nat) : Regular (posts (n + 1)) (2 * n + 1) where
  out _ := (fins (n + 1)).map (·, true) ++ (fins (n + 1)).map (·, false)
  nodup _ := by
    refine nodup_join ?_ ?_ ?_
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact (fins_nodup _).imp fun ne e => ne (congrArg Prod.fst e)
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact (fins_nodup _).imp fun ne e => ne (congrArg Prod.fst e)
    · intro x a b
      obtain ⟨_, _, a⟩ := List.mem_map.1 a
      obtain ⟨_, _, b⟩ := List.mem_map.1 b
      rw [← a] at b
      cases congrArg Prod.snd b
  mem _ e := by
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    obtain ⟨i, b⟩ := e
    cases b
    · exact List.mem_append_right _ (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)
  length _ := by
    rw [List.length_append, List.length_map, List.length_map, fins_length]; omega

/-- **The exact size when the shape is seen.** The same number holds in every maze with `d+1` ways
from each place, also with double corridors, when we look at the taut thread itself. -/
theorem shape_size {d} (R : Regular G d) (L : Nat) :
    (∃ (F : Mech (Tight G o (upTo L))) (fin : Listed F.State), @size _ fin = count d L ∧
      Alike (thread G o (upTo L)) F) ∧
    ∀ (F : Mech (Tight G o (upTo L))) (fin : Listed F.State), Alike (thread G o (upTo L)) F →
      count d L ≤ @size _ fin := by
  obtain ⟨l, h, nd, len⟩ := R.lists o L
  rw [← len, ← listed_size h]
  refine ⟨⟨(unfolding G o _).mech, listed h, rfl,
    Mech.is_iff.1 (thread_is_unfolding G o _)⟩, fun F fin a => ?_⟩
  refine states_needed fin a asLay (fun a b t => ?_) _ (listed_nodup h nd)
  obtain ⟨rel, m, r⟩ := t
  have : tight (asLay b) = tight (asLay a) := m.look r
  rw [tight_asLay, tight_asLay] at this
  exact this.symm

/-- **A string around `n+1` posts.** For length `L` it has `count (2 n + 1) L` states. -/
theorem posts_size (n L : Nat) :
    (∃ (F : Mech (Tight (posts (n + 1)) () (upTo L))) (fin : Listed F.State),
      @size _ fin = count (2 * n + 1) L ∧ Alike (thread (posts (n + 1)) () (upTo L)) F) ∧
    ∀ (F : Mech (Tight (posts (n + 1)) () (upTo L))) (fin : Listed F.State),
      Alike (thread (posts (n + 1)) () (upTo L)) F → count (2 * n + 1) L ≤ @size _ fin :=
  shape_size (posts_regular n) L

/-! ### When nobody sees the turns -/

/-- We see only whether the thread is free. -/
noncomputable def dark (G : Maze) (o : G.Place) (S : Supply) : Mech Prop where
  State := Lay G o S
  step v w := Moves v.1 w.1
  look s := pull s.1 = []

/-- Two positions joined by a move. -/
def twoPlaces : Puzzle Prop := ⟨(· ≠ ·), fun _ h => h rfl⟩

theorem dark_settle {s t : Lay G o S} {k : Nat} (p : (thread G o S).Play s k t) :
    k = 0 → (dark G o S).Play s 0 t := by
  induction p with
  | stay => exact fun _ => .stay
  | still _ h e ih =>
    exact fun z => .still (ih z) h (congrArg (fun t : Tight G o S => (t.1 = [])) e)
  | turn => exact fun z => absurd z (Nat.succ_ne_zero _)

theorem dark_free : ∀ (w : List G.Way) (l : Lies o w ∧ S.fits w.length), Taut w → w ≠ [] →
    (dark G o S).Play ⟨w, l⟩ 1 ⟨[], trivial, S.zero⟩
  | [], _, _, h => absurd rfl h
  | [e], l, t, _ => by
    refine .turn (k := 0) .stay (.inr (.inl ⟨e, rfl⟩)) ?_
    show (pull [] = []) ≠ (pull [e] = [])
    rw [pull_of_taut t]
    intro h
    exact absurd (h.mp rfl) (List.cons_ne_nil _ _)
  | e :: f :: w, l, t, _ => by
    have l' : Lies o (f :: w) ∧ S.fits (f :: w).length := ⟨l.1.2, S.less (Nat.le_succ _) l.2⟩
    have one : (dark G o S).Play ⟨e :: f :: w, l⟩ 0 ⟨f :: w, l'⟩ := by
      refine .still .stay (.inr (.inl ⟨e, rfl⟩)) ?_
      show (pull (f :: w) = []) = (pull (e :: f :: w) = [])
      rw [pull_of_taut t, pull_of_taut t.2]
      simp
    have := one.trans (dark_free (f :: w) l' t.2 (List.cons_ne_nil _ _))
    rwa [Nat.zero_add] at this

/-- **Turns that nobody sees are worth nothing.** If the player sees only whether the thread is free,
then a thread of any length in any maze is a switch with two positions. All that is needed is
one corridor at the start and thread for it. -/
theorem dark_is_switch (e : G.Way) (he : G.src e = o) (one : S.fits 1) :
    (dark G o S).Is twoPlaces := by
  have out : Lies o [e] ∧ S.fits [e].length := ⟨⟨he, trivial⟩, one⟩
  have bound : pull [e] ≠ [] := by rw [pull_of_taut (show Taut [e] from trivial)]; exact List.cons_ne_nil _ _
  rw [Mech.is_iff]
  refine ⟨fun s p => p = (dark G o S).look s, Match.of_steps (fun r => r) ?_ ?_, fun s => ⟨_, rfl⟩,
    fun p => ?_⟩
  · intro s p s' r h
    subst r
    by_cases x : (dark G o S).look s' = (dark G o S).look s
    · exact ⟨0, _, .stay, x.symm, fun _ => rfl, fun y => absurd x y⟩
    · exact ⟨1, _, .turn .stay (fun y => x y.symm) x, rfl, fun y => absurd y x, fun _ => rfl⟩
  · intro s p q r h
    subst r
    have ne : q ≠ (dark G o S).look s := fun y => h y.symm
    suffices ∃ s', (dark G o S).Play s 1 s' ∧ q = (dark G o S).look s' by
      obtain ⟨s', p, r⟩ := this
      exact ⟨1, s', p, r, fun y => absurd y ne, fun _ => rfl⟩
    have rest := dark_settle (settle s) rfl
    by_cases free : pull s.1 = []
    · have q' : ¬ q := fun hq => ne (propext ⟨fun _ => free, fun _ => hq⟩)
      have eq : asLay (tight s) = ⟨[], trivial, S.zero⟩ := Subtype.ext free
      rw [eq] at rest
      refine ⟨⟨[e], out⟩, .turn rest (.inl ⟨e, rfl⟩) ?_,
        propext ⟨fun h => absurd h q', fun h => absurd h bound⟩⟩
      exact fun h => bound (h.mpr rfl)
    · have q' : q := Classical.byContradiction fun hq =>
        ne (propext ⟨fun h => absurd h hq, fun h => absurd h free⟩)
      have := rest.trans (dark_free _ (asLay (tight s)).2 (pull_taut _) free)
      rw [Nat.zero_add] at this
      exact ⟨_, this, propext ⟨fun _ => rfl, fun _ => q'⟩⟩
  · by_cases hp : p
    · exact ⟨⟨[], trivial, S.zero⟩, propext ⟨fun _ => rfl, fun _ => hp⟩⟩
    · exact ⟨⟨[e], out⟩, propext ⟨fun h => absurd h hp, fun h => absurd h bound⟩⟩

end WindingString

#print axioms WindingString.one_taut_shape
#print axioms WindingString.thread_is_unfolding
#print axioms WindingString.routes_are_walks
#print axioms WindingString.price_needed
#print axioms WindingString.price_enough
#print axioms WindingString.lamp_tells_all
#print axioms WindingString.nothing_iff_no_loop
#print axioms WindingString.thread_size
#print axioms WindingString.count_closed
#print axioms WindingString.one_post
#print axioms WindingString.posts_size
#print axioms WindingString.dark_is_switch
