-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Taking loose parts off one by one has no wrong order.

A burr, a packing, a trick box or a tangle is a set of loose rigid parts in a fixed frame. The
parts may slide and turn together in any way, and it may take many motions before a part comes
off. Two things are assumed. Every motion can be run backward. A part that is off is never in the
way and never needed. Nothing else is assumed about shapes, space or the number of parts.

A motion is a track for every part, such as a path of poses. All rules are about one part and the
frame, or about two parts on their tracks. So nothing has to be assumed about the whole set.

What is proved:

* `others_home`. Parts that are off together can be off while every other part is back at home.
  To get there, none of the parts that are off has to return.
* `never_back`. Take off some parts in any way. Every arrangement that could be reached before can
  still be reached by the other parts, with these parts off all the time.
* `no_trap`. If the whole thing can be taken apart at all, it can be taken apart from every
  position that the player has reached, and no part has to go back in on the way.
* `no_return`. Putting a part back never helps and never saves a motion. For every play there is
  one with the same number of motions in which no part goes back in.
* `easier`. A part that can come off next can still come off next after more parts are off.
* `exchange` and `greedy`. The possible orders of taking off form an antimatroid. Every order that
  is begun can be finished. `Order.play` turns an order into a play. `order_of_play` turns a play
  that takes at most one further part off in each motion into an order.
* `every_antimatroid`. The converse, for parts with finitely many places. Take any finite
  antimatroid, given by its orders. There is a cabinet of keys with one captive rod for each key
  whose keys come off in exactly these orders. Each rule is about one key and one rod. A key has
  the places home, half out and off on one line. A rod has a neutral place and one place for each
  alternative, and it changes places only through the neutral one. By `next_iff` a key can come off
  next exactly when one of its alternatives, a list of other keys, is off already.
* `tool_returns` and `catch_traps`. Both assumptions are needed. If a part is needed as a tool, a
  part that is off may have to go back in. If one catch works one way only, the player can be
  trapped.

What was known. M. Goldwasser and R. Motwani, Complexity measures for assembly sequences (1999,
https://cs.slu.edu/~goldwasser/publications/IJCGA1999.pdf), Section 3.1, note that removing parts
never invalidates a step that takes a group straight off, so there are no false dead ends.
D. Eppstein, Parts assembly and antimatroids (2008,
https://11011110.github.io/blog/2008/12/02/parts-assembly-and.html), describes the 24 states of a
six-piece burr by an antimatroid, with the other pieces at rest. Here the other parts may move, and
the reason is that their motion runs backward without the part that is off. E. Demaine, M. Demaine
and R. Uehara, Any monotone Boolean function can be realized by interlocked polygons (2012,
https://core.ac.uk/download/20024908.pdf), build flat shapes in which the rest comes free exactly
when the removed shapes satisfy a given monotone rule, with helper shapes. No earlier source was
found for the orders of parts that first have to be moved about, or for `every_antimatroid`.

What is not covered. Friction, parts that bend or break, and parts that hold each other up against
gravity. In an order the parts come off one at a time. Parts that leave together are covered by
`others_home`, `never_back`, `no_trap` and `no_return` only. `every_antimatroid` speaks of places
and rules, not of solid shapes, and it does not count rods or places.
-/

set_option autoImplicit false

namespace TakeOrders
open Classical

variable {Part Place Track : Type}

/-- Loose parts in a frame. A track is one motion of one part, for example a path of poses. -/
structure Parts (Part Place Track : Type) where
  /-- the place of a part that is off -/
  off : Place
  start : Track → Place
  stop : Track → Place
  /-- the part can follow the track inside the frame -/
  free : Part → Track → Prop
  /-- two parts can follow their tracks at the same time without touching -/
  apart : Part → Part → Track → Track → Prop
  /-- every track runs backward -/
  back : Track → Track
  start_back : ∀ m, start (back m) = stop m
  stop_back : ∀ m, stop (back m) = start m
  free_back : ∀ {p m}, free p m → free p (back m)
  apart_back : ∀ {p q m n}, apart p q m n → apart p q (back m) (back n)
  /-- a part that is off can stay off and is then in nobody's way -/
  idle : Track
  start_idle : start idle = off
  stop_idle : stop idle = off
  free_idle : ∀ p, free p idle
  idle_apart : ∀ p q n, apart p q idle n
  apart_idle : ∀ p q m, apart p q m idle

variable (P : Parts Part Place Track)

/-- One motion of all parts together. The parts in `S` stay off. -/
def Move (S : Part → Prop) (s t : Part → Place) : Prop :=
  ∃ m : Part → Track, (∀ p, P.start (m p) = s p ∧ P.stop (m p) = t p ∧ P.free p (m p)) ∧
    (∀ p q, p ≠ q → P.apart p q (m p) (m q)) ∧ ∀ p, S p → m p = P.idle

/-- At this stop the parts in `S` are off and the parts in `K` are not. -/
def Stop (S K : Part → Prop) (s : Part → Place) : Prop :=
  (∀ p, S p → s p = P.off) ∧ ∀ p, K p → s p ≠ P.off

/-- A play. The parts in `S` are off all the time. The parts in `K` are off at no stop. -/
inductive Play (S K : Part → Prop) : (Part → Place) → (Part → Place) → Prop
  | rest {s} : Stop P S K s → Play S K s s
  | next {s t u} : Play S K s t → Move P S t u → Stop P S K u → Play S K s u

/-- The same arrangement with the parts in `A` taken off. -/
noncomputable def take (A : Part → Prop) (s : Part → Place) : Part → Place :=
  fun p => if A p then P.off else s p

def None : Part → Prop := fun _ => False

variable {P} {S T K A : Part → Prop} {s t u h : Part → Place}

theorem take_in {p : Part} (a : A p) : take P A s p = P.off := if_pos a
theorem take_out {p : Part} (a : ¬ A p) : take P A s p = s p := if_neg a

theorem take_same (a : ∀ p, A p → s p = P.off) : take P A s = s := by
  funext p
  by_cases h : A p
  · rw [take_in h, a p h]
  · exact take_out h

theorem take_take : take P A (take P S s) = take P (fun p => S p ∨ A p) s := by
  funext p
  by_cases a : A p
  · exact (take_in a).trans (take_in (A := fun p => S p ∨ A p) (Or.inr a)).symm
  · refine (take_out a).trans ?_
    by_cases b : S p
    · exact (take_in b).trans (take_in (A := fun p => S p ∨ A p) (Or.inl b)).symm
    · exact (take_out b).trans (take_out (A := fun p => S p ∨ A p) (fun h => h.elim b a)).symm

theorem take_alike (a : ∀ p, S p ↔ A p) : take P S s = take P A s :=
  congrArg (fun S => take P S s) (funext fun p => propext (a p))

theorem Play.ends (p : Play P S K s t) : Stop P S K s ∧ Stop P S K t := by
  induction p with
  | rest h => exact ⟨h, h⟩
  | next _ _ h ih => exact ⟨ih.1, h⟩

theorem Play.trans (p : Play P S K s t) (q : Play P S K t u) : Play P S K s u := by
  induction q with
  | rest _ => exact p
  | next _ m h ih => exact ih.next m h

theorem Move.back (m : Move P S s t) : Move P S t s := by
  obtain ⟨m, ends, clear, still⟩ := m
  refine ⟨fun p => if S p then P.idle else P.back (m p), fun p => ?_, fun p q ne => ?_, fun p a => if_pos a⟩
  · by_cases a : S p
    · obtain ⟨b, c, _⟩ := ends p
      rw [still p a] at b c
      simp only [if_pos a]
      exact ⟨P.start_idle.trans (P.stop_idle.symm.trans c), P.stop_idle.trans (P.start_idle.symm.trans b),
        P.free_idle p⟩
    · simp only [if_neg a]
      exact ⟨(P.start_back _).trans (ends p).2.1, (P.stop_back _).trans (ends p).1, P.free_back (ends p).2.2⟩
  · by_cases a : S p
    · simp only [if_pos a]; exact P.idle_apart _ _ _
    · by_cases b : S q
      · simp only [if_pos b]; exact P.apart_idle _ _ _
      · simp only [if_neg a, if_neg b]; exact P.apart_back (clear p q ne)

theorem Play.back (p : Play P S K s t) : Play P S K t s := by
  induction p with
  | rest h => exact .rest h
  | next q m h ih => exact (Play.next (.rest h) m.back q.ends.2).trans ih

/-- The main step. Run the same motion without the parts in `A`. -/
theorem Move.without (A : Part → Prop) (m : Move P S s t) :
    Move P (fun p => S p ∨ A p) (take P A s) (take P A t) := by
  obtain ⟨m, ends, clear, still⟩ := m
  refine ⟨fun p => if A p then P.idle else m p, fun p => ?_, fun p q ne => ?_, fun p a => ?_⟩
  · by_cases a : A p
    · simp only [if_pos a, take_in a]; exact ⟨P.start_idle, P.stop_idle, P.free_idle p⟩
    · simp only [if_neg a, take_out a]; exact ends p
  · by_cases a : A p
    · simp only [if_pos a]; exact P.idle_apart _ _ _
    · by_cases b : A q
      · simp only [if_pos b]; exact P.apart_idle _ _ _
      · simp only [if_neg a, if_neg b]; exact clear p q ne
  · by_cases b : A p
    · exact if_pos b
    · exact (if_neg b).trans (still p (a.resolve_right b))

theorem Stop.without (A : Part → Prop) (h : Stop P S K s) :
    Stop P (fun p => S p ∨ A p) (fun p => K p ∧ ¬ A p) (take P A s) := by
  refine ⟨fun p a => ?_, fun p k => ?_⟩
  · by_cases b : A p
    · exact take_in b
    · rw [take_out b]; exact h.1 p (a.resolve_right b)
  · rw [take_out k.2]; exact h.2 p k.1

theorem Play.without (A : Part → Prop) (p : Play P S K s t) :
    Play P (fun p => S p ∨ A p) (fun p => K p ∧ ¬ A p) (take P A s) (take P A t) := by
  induction p with
  | rest h => exact .rest (h.without A)
  | next _ m h ih => exact ih.next (m.without A) (h.without A)

theorem Play.weaken {S' K' : Part → Prop} (a : ∀ p, S' p → S p) (b : ∀ p, K' p → K p)
    (p : Play P S K s t) : Play P S' K' s t := by
  have stop : ∀ {x}, Stop P S K x → Stop P S' K' x :=
    fun h => ⟨fun p k => h.1 p (a p k), fun p k => h.2 p (b p k)⟩
  induction p with
  | rest h => exact .rest (stop h)
  | next _ m h ih =>
    obtain ⟨m, e, c, i⟩ := m
    exact ih.next ⟨m, e, c, fun p k => i p (a p k)⟩ (stop h)

/-- Parts that are off together can be off while all others are at home. None of them has to
return on the way. -/
theorem others_home (p : Play P None None h t) (a : ∀ x, A x → t x = P.off) :
    Play P A None t (take P A h) := by
  have q := p.back.without A
  rw [take_same a] at q
  exact q.weaken (fun _ k => Or.inr k) (fun _ k => k.elim)

/-- Whatever could be reached from home can be reached with the parts in `A` off all the time. -/
theorem never_back (p : Play P None None h t) (a : ∀ x, A x → t x = P.off)
    (q : Play P None None h u) : Play P A None t (take P A u) :=
  (others_home p a).trans ((q.without A).weaken (fun _ k => Or.inr k) (fun _ k => k.elim))

/-- There is no trap. If everything can come off, it can come off from every position that has
been reached, and the parts that are off stay off. -/
theorem no_trap (p : Play P None None h t) (a : ∀ x, A x → t x = P.off)
    (q : Play P None None h u) (all : ∀ x, u x = P.off) : Play P A None t u := by
  have r := never_back p a q
  rwa [take_same (fun x _ => all x)] at r

/-! ### Putting a part back never helps -/

/-- Any play, with the number of its motions. Parts may come off and go back in. -/
inductive Walk (P : Parts Part Place Track) : Nat → (Part → Place) → (Part → Place) → Prop
  | rest {s} : Walk P 0 s s
  | next {k s t u} : Walk P k s t → Move P None t u → Walk P (k + 1) s u

/-- A play in which every part that is off stays off. -/
inductive Down (P : Parts Part Place Track) : Nat → (Part → Place) → (Part → Place) → Prop
  | rest {s} : Down P 0 s s
  | next {k s t u} : Down P k s t → Move P (fun p => t p = P.off) t u → Down P (k + 1) s u

/-- Putting a part back never helps and never saves a motion. For every play there is a play with
the same number of motions in which no part goes back in. At its end every part that was off at
any time is off, and all others stand as before. -/
theorem no_return {k : Nat} (w : Walk P k s t) :
    ∃ u, Down P k s u ∧ (∀ p, t p = P.off → u p = P.off) ∧ ∀ p, u p = P.off ∨ u p = t p := by
  induction w with
  | rest => exact ⟨_, .rest, fun _ e => e, fun _ => Or.inr rfl⟩
  | @next k s t v _ m ih =>
    obtain ⟨u, d, _, same⟩ := ih
    have e : take P (fun p => u p = P.off) t = u := by
      funext p
      by_cases c : u p = P.off
      · exact (take_in (A := fun p => u p = P.off) c).trans c.symm
      · exact (take_out (A := fun p => u p = P.off) c).trans ((same p).resolve_left c).symm
    have n := m.without (fun p => u p = P.off)
    rw [e] at n
    obtain ⟨m, ends, clear, still⟩ := n
    refine ⟨_, d.next ⟨m, ends, clear, fun p a => still p (Or.inr a)⟩, fun p a => ?_, fun p => ?_⟩
    · by_cases c : u p = P.off
      · exact take_in (A := fun p => u p = P.off) c
      · exact (take_out (A := fun p => u p = P.off) c).trans a
    · by_cases c : u p = P.off
      · exact Or.inl (take_in (A := fun p => u p = P.off) c)
      · exact Or.inr (take_out (A := fun p => u p = P.off) c)

/-! ### Orders -/

/-- With the parts in `S` off and all others at home, `p` can come off next. No other part is off
at a stop on the way. -/
def Next (P : Parts Part Place Track) (h : Part → Place) (S : Part → Prop) (p : Part) : Prop :=
  ∃ t, Play P S (fun q => ¬ S q ∧ q ≠ p) (take P S h) t ∧ t p = P.off

/-- When `p` is off, the others can go home again. -/
theorem Next.home {p : Part} (n : Next P h S p) :
    Play P S (fun q => ¬ S q ∧ q ≠ p) (take P S h) (take P (fun q => S q ∨ q = p) h) := by
  obtain ⟨t, a, e⟩ := n
  have b := a.back.without (fun q => q = p)
  rw [take_same (fun q k => k ▸ e), take_take] at b
  exact a.trans (b.weaken (fun _ k => Or.inl k) (fun q k => ⟨k, k.2⟩))

/-- Taking off more parts makes nothing harder. -/
theorem easier {p : Part} (st : ∀ q, S q → T q) (n : Next P h S p) : Next P h T p := by
  obtain ⟨t, a, e⟩ := n
  have b := a.without T
  have same : take P T (take P S h) = take P T h :=
    take_take.trans (take_alike fun q => ⟨fun k => k.elim (st q) id, Or.inr⟩)
  rw [same] at b
  refine ⟨take P T t, b.weaken (fun _ k => Or.inr k)
    (fun q k => ⟨⟨fun c => k.1 (st q c), k.2⟩, k.1⟩), ?_⟩
  by_cases c : T p
  · exact take_in c
  · rw [take_out c]; exact e

/-- An order of taking parts off. The last one stands first in the list. -/
inductive Order (P : Parts Part Place Track) (h : Part → Place) : List Part → Prop
  | nil : Order P h []
  | cons {l p} : Order P h l → p ∉ l → Next P h (· ∈ l) p → Order P h (p :: l)

/-- An order is a play, and it ends with the listed parts off and all others at home. -/
theorem Order.play {l : List Part} (o : Order P h l) : Play P None None h (take P (· ∈ l) h) := by
  induction o with
  | nil =>
    have e : take P (· ∈ ([] : List Part)) h = h := funext fun p => take_out (List.not_mem_nil p)
    rw [e]; exact .rest ⟨fun _ k => k.elim, fun _ k => k.elim⟩
  | @cons l p _ _ n ih =>
    have e : take P (· ∈ p :: l) h = take P (fun q => q ∈ l ∨ q = p) h :=
      take_alike fun q => List.mem_cons.trans Or.comm
    rw [e]
    exact ih.trans (n.home.weaken (fun _ k => k.elim) (fun _ k => k.elim))

/-- The exchange rule of antimatroids. If one order has a part that another lacks, then one of its
parts can be added to the other. -/
theorem exchange {l k : List Part} (a : Order P h l) (b : Order P h k) (more : ∃ x, x ∈ k ∧ x ∉ l) :
    ∃ x, x ∈ k ∧ x ∉ l ∧ Order P h (x :: l) := by
  induction b with
  | nil => obtain ⟨x, i, _⟩ := more; exact absurd i (List.not_mem_nil x)
  | @cons k p _ _ n ih =>
    by_cases c : ∃ x, x ∈ k ∧ x ∉ l
    · obtain ⟨x, i, j, o⟩ := ih c
      exact ⟨x, List.mem_cons_of_mem _ i, j, o⟩
    · have sub : ∀ x, x ∈ k → x ∈ l := fun x i => byContradiction fun j => c ⟨x, i, j⟩
      obtain ⟨x, i, j⟩ := more
      have e : x = p := (List.mem_cons.1 i).resolve_right (fun i => j (sub x i))
      subst e
      exact ⟨x, i, j, .cons a j (easier sub n)⟩

theorem filter_less {l : List Part} (f g : Part → Bool) (le : ∀ x, x ∈ l → g x = true → f x = true) :
    (l.filter g).length ≤ (l.filter f).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have r := ih (fun y i => le y (List.mem_cons_of_mem _ i))
    have q := le x (List.mem_cons_self _ _)
    cases hg : g x <;> cases hf : f x
    · simpa [hg, hf] using r
    · simp only [List.filter_cons, hg, hf]; exact Nat.le_succ_of_le r
    · rw [q hg] at hf; exact absurd hf (by decide)
    · simp only [List.filter_cons, hg, hf]; exact Nat.succ_le_succ r

theorem filter_fewer {l : List Part} (f g : Part → Bool) (le : ∀ x, x ∈ l → g x = true → f x = true)
    {x : Part} (i : x ∈ l) (fx : f x = true) (gx : g x = false) :
    (l.filter g).length < (l.filter f).length := by
  induction l with
  | nil => exact absurd i (List.not_mem_nil x)
  | cons y l ih =>
    have le' : ∀ x, x ∈ l → g x = true → f x = true := fun z j => le z (List.mem_cons_of_mem _ j)
    by_cases e : x = y
    · subst e
      have r := filter_less f g le'
      simp only [List.filter_cons, fx, gx]
      exact Nat.lt_succ_of_le r
    · have r := ih le' ((List.mem_cons.1 i).resolve_left e)
      have q := le y (List.mem_cons_self _ _)
      cases hg : g y <;> cases hf : f y
      · simpa [hg, hf] using r
      · simp only [List.filter_cons, hg, hf]; exact Nat.lt_succ_of_lt r
      · rw [q hg] at hf; exact absurd hf (by decide)
      · simp only [List.filter_cons, hg, hf]; exact Nat.succ_lt_succ r

/-- Every order that is begun can be finished. -/
theorem greedy {l k : List Part} (a : Order P h l) (b : Order P h k) :
    ∃ e, Order P h (e ++ l) ∧ ∀ x, x ∈ k → x ∈ e ++ l := by
  have main : ∀ (n : Nat) (l : List Part), Order P h l →
      (k.filter (fun x => decide (x ∉ l))).length ≤ n →
      ∃ e, Order P h (e ++ l) ∧ ∀ x, x ∈ k → x ∈ e ++ l := by
    intro n
    induction n with
    | zero =>
      intro l a le
      refine ⟨[], a, fun x i => byContradiction fun j => ?_⟩
      have z := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 le)
      have m : x ∈ k.filter (fun x => decide (x ∉ l)) := List.mem_filter.2 ⟨i, decide_eq_true j⟩
      rw [z] at m; exact List.not_mem_nil x m
    | succ n ih =>
      intro l a le
      by_cases more : ∃ x, x ∈ k ∧ x ∉ l
      · obtain ⟨x, i, j, o⟩ := exchange a b more
        have lt := filter_fewer (l := k) (fun y => decide (y ∉ l)) (fun y => decide (y ∉ x :: l))
          (fun y _ q => decide_eq_true fun m => of_decide_eq_true q (List.mem_cons_of_mem _ m)) i
          (decide_eq_true j) (decide_eq_false fun q => q (List.mem_cons_self _ _))
        obtain ⟨e, o', all⟩ := ih (x :: l) o (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le))
        refine ⟨e ++ [x], ?_, fun y m => ?_⟩
        · rw [List.append_assoc]; exact o'
        · rw [List.append_assoc]; exact all y m
      · exact ⟨[], a, fun x i => byContradiction fun j => more ⟨x, i, j⟩⟩
  exact main _ l a (Nat.le_refl _)

/-- A play in which every motion takes at most one further part off. Parts may return. -/
inductive OneByOne (P : Parts Part Place Track) : (Part → Place) → (Part → Place) → Prop
  | rest {s} : OneByOne P s s
  | next {s t u} : OneByOne P s t → Move P None t u →
      (∀ p q, t p ≠ P.off → t q ≠ P.off → u p = P.off → u q = P.off → p = q) → OneByOne P s u

/-- If a play takes parts off one at a time and puts some back in between, there is an order with
all the parts that were off at its end. -/
theorem order_of_play (home : ∀ p, h p ≠ P.off) (w : OneByOne P h t) :
    ∃ l, Order P h l ∧ ∀ p, t p = P.off → p ∈ l := by
  have main : ∃ l, Order P h l ∧ (∀ p, t p = P.off → p ∈ l) ∧
      Play P None (fun p => p ∉ l) h t := by
    induction w with
    | rest => exact ⟨[], .nil, fun p k => absurd k (home p),
        .rest ⟨fun _ k => k.elim, fun p _ => home p⟩⟩
    | @next t u _ m one ih =>
      obtain ⟨l, o, all, play⟩ := ih
      by_cases new : ∃ p, u p = P.off ∧ p ∉ l
      · obtain ⟨p, pu, pl⟩ := new
        have only : ∀ q, u q = P.off → q ∈ p :: l := fun q qu => by
          by_cases ql : q ∈ l
          · exact List.mem_cons_of_mem _ ql
          · have e : q = p := one q p (fun k => ql (all q k)) (fun k => pl (all p k)) qu pu
            exact e ▸ List.mem_cons_self _ _
        have play' : Play P None (fun q => q ∉ p :: l) h u :=
          (play.weaken (fun _ k => k) (fun q k j => k (List.mem_cons_of_mem _ j))).next m
            ⟨fun _ k => k.elim, fun q k e => k (only q e)⟩
        have n : Next P h (· ∈ l) p := by
          refine ⟨take P (· ∈ l) u, (play'.without (· ∈ l)).weaken (fun _ k => Or.inr k) ?_, ?_⟩
          · intro q k
            exact ⟨fun j => (List.mem_cons.1 j).elim k.2 k.1, k.1⟩
          · rw [take_out pl]; exact pu
        exact ⟨p :: l, .cons o pl n, only, play'⟩
      · have only : ∀ q, u q = P.off → q ∈ l := fun q k => byContradiction fun j => new ⟨q, k, j⟩
        exact ⟨l, o, only, play.next m ⟨fun _ k => k.elim, fun q k e => k (only q e)⟩⟩
  obtain ⟨l, o, all, _⟩ := main
  exact ⟨l, o, all⟩

/-! ### Every antimatroid is an order of taking off -/

/-- Places. A key is at home, half out or off. A rod stands at a number. -/
inductive Spot
  | home | half | off
  | rod (i : Nat)

variable {Key : Type}

/-- A key that is half out needs its own rod away from zero. A rod at `i + 1` needs all keys of
alternative `i` to be off. -/
def Clear (Alt : Key → List (List Key)) (k j : Key) (x y : Spot) : Prop :=
  (x = .half → k = j → y ≠ .rod 0) ∧
    ∀ i a, y = .rod (i + 1) → (Alt j)[i]? = some a → k ∈ a → x = .off

/-- Two parts fit together. Keys never meet keys and rods never meet rods. -/
def Fit (Alt : Key → List (List Key)) : Key ⊕ Key → Key ⊕ Key → Spot → Spot → Prop
  | .inl k, .inr j, x, y => Clear Alt k j x y
  | .inr j, .inl k, y, x => Clear Alt k j x y
  | _, _, _, _ => True

/-- A key comes off through the half way place only. A rod changes its number only through zero. -/
def Runs (Alt : Key → List (List Key)) : Key ⊕ Key → Spot → Spot → Prop
  | .inl _, .home, .home => True
  | .inl _, .home, .half => True
  | .inl _, .half, .home => True
  | .inl _, .half, .half => True
  | .inl _, .half, .off => True
  | .inl _, .off, .half => True
  | .inr j, .rod a, .rod b => (a ≤ (Alt j).length ∧ b ≤ (Alt j).length) ∧ (a = b ∨ a = 0 ∨ b = 0)
  | _, .off, .off => True
  | _, _, _ => False

theorem runs_back {Alt : Key → List (List Key)} : ∀ {p : Key ⊕ Key} {x y : Spot},
    Runs Alt p x y → Runs Alt p y x
  | .inl _, .home, .home, r => r
  | .inl _, .home, .half, r => r
  | .inl _, .half, .home, r => r
  | .inl _, .half, .half, r => r
  | .inl _, .half, .off, r => r
  | .inl _, .off, .half, r => r
  | .inl _, .off, .off, r => r
  | .inr _, .rod _, .rod _, r => ⟨⟨r.1.2, r.1.1⟩, r.2.elim (fun e => .inl e.symm) (fun e => .inr e.symm)⟩
  | .inr _, .off, .off, r => r

theorem clear_off_key {Alt : Key → List (List Key)} {k j : Key} {y : Spot} : Clear Alt k j .off y :=
  ⟨fun e => Spot.noConfusion e, fun _ _ _ _ _ => rfl⟩

theorem clear_off_rod {Alt : Key → List (List Key)} {k j : Key} {x : Spot} : Clear Alt k j x .off :=
  ⟨fun _ _ e => Spot.noConfusion e, fun _ _ e => Spot.noConfusion e⟩

/-- Keys and rods. Only two parts at a time have a rule. -/
def cabinet (Alt : Key → List (List Key)) : Parts (Key ⊕ Key) Spot (Spot × Spot) where
  off := .off
  start := Prod.fst
  stop := Prod.snd
  free p m := Runs Alt p m.1 m.2
  apart p q m n := Fit Alt p q m.1 n.1 ∧ Fit Alt p q m.2 n.2
  back m := (m.2, m.1)
  start_back _ := rfl
  stop_back _ := rfl
  free_back := runs_back
  apart_back h := ⟨h.2, h.1⟩
  idle := (.off, .off)
  start_idle := rfl
  stop_idle := rfl
  free_idle p := by cases p <;> exact trivial
  idle_apart p q n := by
    cases p <;> cases q
    · exact ⟨trivial, trivial⟩
    · exact ⟨clear_off_key, clear_off_key⟩
    · exact ⟨clear_off_rod, clear_off_rod⟩
    · exact ⟨trivial, trivial⟩
  apart_idle p q n := by
    cases p <;> cases q
    · exact ⟨trivial, trivial⟩
    · exact ⟨clear_off_rod, clear_off_rod⟩
    · exact ⟨clear_off_key, clear_off_key⟩
    · exact ⟨trivial, trivial⟩

/-- All keys and rods at home. -/
def closed : Key ⊕ Key → Spot
  | .inl _ => .home
  | .inr _ => .rod 0

theorem closed_in (p : Key ⊕ Key) : closed p ≠ .off := by
  cases p <;> exact fun e => Spot.noConfusion e

/-- All pairs fit. -/
def Good (Alt : Key → List (List Key)) (s : Key ⊕ Key → Spot) : Prop :=
  ∀ k j, Clear Alt k j (s (.inl k)) (s (.inr j))

theorem good_fit {Alt : Key → List (List Key)} {s : Key ⊕ Key → Spot} (g : Good Alt s)
    (p q : Key ⊕ Key) : Fit Alt p q (s p) (s q) := by
  cases p <;> cases q
  · trivial
  · exact g _ _
  · exact g _ _
  · trivial

theorem good_move {Alt : Key → List (List Key)} {s t : Key ⊕ Key → Spot} {S : Key ⊕ Key → Prop}
    (a : Good Alt s) (b : Good Alt t) (r : ∀ p, Runs Alt p (s p) (t p))
    (still : ∀ p, S p → s p = .off ∧ t p = .off) : Move (cabinet Alt) S s t :=
  ⟨fun p => (s p, t p), fun p => ⟨rfl, rfl, r p⟩,
    fun p q _ => ⟨good_fit a p q, good_fit b p q⟩,
    fun p k => Prod.ext (still p k).1 (still p k).2⟩

/-- With the keys in `S` off, key `k` can come off next exactly when one of its alternatives
lies in `S`. -/
theorem next_iff (Alt : Key → List (List Key)) (S : Key ⊕ Key → Prop) (rods : ∀ j, ¬ S (.inr j))
    (k : Key) (out : ¬ S (.inl k)) : Next (cabinet Alt) closed S (.inl k) ↔
      ∃ a, a ∈ Alt k ∧ ∀ q, q ∈ a → S (.inl q) := by
  constructor
  · rintro ⟨t, play, e⟩
    have main : ∀ {s t}, Play (cabinet Alt) S (fun q => ¬ S q ∧ q ≠ .inl k) s t →
        s (.inl k) = .home → t (.inl k) = .home ∨ ∃ a, a ∈ Alt k ∧ ∀ q, q ∈ a → S (.inl q) := by
      intro s t play start
      induction play with
      | rest _ => exact Or.inl start
      | @next t u _ m stop ih =>
        rcases ih with th | done
        · obtain ⟨m, ends, clear, _⟩ := m
          obtain ⟨a1, a2, a3⟩ := ends (.inl k)
          obtain ⟨_, b2, b3⟩ := ends (.inr k)
          have fit := (clear (.inl k) (.inr k) (fun e => Sum.noConfusion e)).2
          have a1' : (m (.inl k)).1 = .home := a1.trans th
          have a2' : (m (.inl k)).2 = u (.inl k) := a2
          have b2' : (m (.inr k)).2 = u (.inr k) := b2
          have a3' : Runs Alt (.inl k) (m (.inl k)).1 (m (.inl k)).2 := a3
          have b3' : Runs Alt (.inr k) (m (.inr k)).1 (m (.inr k)).2 := b3
          have fit' : Clear Alt k k (m (.inl k)).2 (m (.inr k)).2 := fit
          have rk : u (.inr k) ≠ .off :=
            stop.2 (.inr k) ⟨rods k, fun e => Sum.noConfusion e⟩
          rw [a1', a2'] at a3'
          rw [b2'] at b3'
          rw [a2', b2'] at fit'
          cases c : u (.inl k) with
          | home => exact Or.inl rfl
          | off => rw [c] at a3'; exact a3'.elim
          | rod i => rw [c] at a3'; exact a3'.elim
          | half =>
            right
            cases d : u (.inr k) with
            | off => exact absurd d rk
            | home => rw [d] at b3'; cases h : (m (.inr k)).1 <;> rw [h] at b3' <;> exact b3'.elim
            | half => rw [d] at b3'; cases h : (m (.inr k)).1 <;> rw [h] at b3' <;> exact b3'.elim
            | rod i =>
              cases i with
              | zero => exact absurd d (fit'.1 c rfl)
              | succ i =>
                have le : i < (Alt k).length := by
                  rw [d] at b3'
                  cases h : (m (.inr k)).1 <;> rw [h] at b3'
                  · exact b3'.elim
                  · exact b3'.elim
                  · exact b3'.elim
                  · exact b3'.1.2
                refine ⟨(Alt k)[i], List.getElem_mem _ _ le, fun q iq => ?_⟩
                have qoff : u (.inl q) = .off := by
                  have f := (clear (.inl q) (.inr k) (fun e => Sum.noConfusion e)).2
                  have q2 : (m (.inl q)).2 = u (.inl q) := (ends (.inl q)).2.1
                  have f' : Clear Alt q k (m (.inl q)).2 (m (.inr k)).2 := f
                  rw [q2, b2'] at f'
                  exact f'.2 i _ d (List.getElem?_eq_getElem le) iq
                refine byContradiction fun nq => stop.2 (.inl q) ⟨nq, fun e => ?_⟩ qoff
                rw [e, c] at qoff
                exact Spot.noConfusion qoff
        · exact Or.inr done
    have begin : take (cabinet Alt) S closed (.inl k) = .home := take_out out
    rcases main play begin with c | c
    · exact Spot.noConfusion (c.symm.trans e)
    · exact c
  · rintro ⟨a, ia, sub⟩
    obtain ⟨i, le, ai⟩ := List.getElem_of_mem ia
    let s0 := take (cabinet Alt) S closed
    let s1 : Key ⊕ Key → Spot := fun x => if x = .inr k then .rod (i + 1) else s0 x
    let s2 : Key ⊕ Key → Spot := fun x => if x = .inl k then .half else s1 x
    let s3 : Key ⊕ Key → Spot := fun x => if x = .inl k then .off else s1 x
    have r0 : ∀ j, s0 (.inr j) = .rod 0 := fun j => take_out (rods j)
    have r1 : ∀ j, s1 (.inr j) = if j = k then .rod (i + 1) else .rod 0 := fun j => by
      by_cases e : j = k
      · subst e; show (if _ then _ else _) = _; rw [if_pos rfl, if_pos rfl]
      · show (if _ then _ else _) = _
        rw [if_neg (fun c => e (Sum.inr.inj c)), if_neg e]; exact r0 j
    have l1 : ∀ q, s1 (.inl q) = s0 (.inl q) := fun q => if_neg (fun e => Sum.noConfusion e)
    have k2 : s2 (.inl k) = .half := if_pos rfl
    have k3 : s3 (.inl k) = .off := if_pos rfl
    have o2 : ∀ x, x ≠ .inl k → s2 x = s1 x := fun x e => if_neg e
    have o3 : ∀ x, x ≠ .inl k → s3 x = s1 x := fun x e => if_neg e
    have rr : ∀ j, (Sum.inr j : Key ⊕ Key) ≠ .inl k := fun j e => Sum.noConfusion e
    have l0 : ∀ q, s0 (.inl q) = .home ∨ s0 (.inl q) = .off := fun q => by
      by_cases c : S (.inl q)
      · exact Or.inr (take_in c)
      · exact Or.inl (take_out c)
    have g0 : Good Alt s0 := fun q j => by
      rw [r0 j]
      refine ⟨fun e => ?_, fun _ _ e => ?_⟩
      · rcases l0 q with c | c <;> rw [c] at e <;> exact Spot.noConfusion e
      · exact absurd (Spot.rod.inj e) (Nat.succ_ne_zero _).symm
    have alt : ∀ q j n b, (if j = k then Spot.rod (i + 1) else .rod 0) = .rod (n + 1) →
        (Alt j)[n]? = some b → q ∈ b → s0 (.inl q) = .off := fun q j n b e f iq => by
      by_cases c : j = k
      · subst c
        rw [if_pos rfl] at e
        have n' : i = n := Nat.succ.inj (Spot.rod.inj e)
        subst n'
        rw [List.getElem?_eq_getElem le, ai] at f
        cases f
        exact take_in (sub q iq)
      · rw [if_neg c] at e
        exact absurd (Spot.rod.inj e) (Nat.succ_ne_zero _).symm
    have g1 : Good Alt s1 := fun q j => by
      rw [r1 j, l1 q]
      refine ⟨fun e => ?_, fun n b e f iq => alt q j n b e f iq⟩
      rcases l0 q with c | c <;> rw [c] at e <;> exact Spot.noConfusion e
    have g2 : Good Alt s2 := fun q j => by
      rw [o2 _ (rr j), r1 j]
      by_cases c : q = k
      · subst c
        rw [k2]
        refine ⟨fun _ e => ?_, fun n b e f iq => ?_⟩
        · rw [if_pos e.symm]; exact fun z => Nat.succ_ne_zero _ (Spot.rod.inj z)
        · exact absurd ((take_out out).symm.trans (alt q j n b e f iq)) (closed_in _)
      · rw [o2 _ (fun e => c (Sum.inl.inj e)), l1 q]
        refine ⟨fun _ e => absurd e ?_, fun n b e f iq => alt q j n b e f iq⟩
        rcases l0 q with d | d <;> simp_all
    have g3 : Good Alt s3 := fun q j => by
      by_cases c : q = k
      · subst c; rw [k3]; exact clear_off_key
      · rw [o3 _ (rr j), o3 _ (fun e => c (Sum.inl.inj e))]; exact g1 q j
    have stay : ∀ q, Runs Alt (.inl q) (s0 (.inl q)) (s0 (.inl q)) := fun q => by
      rcases l0 q with c | c <;> rw [c] <;> exact trivial
    have room : ∀ j, (if j = k then i + 1 else 0) ≤ (Alt j).length := fun j => by
      by_cases c : j = k
      · subst c; rw [if_pos rfl]; exact le
      · rw [if_neg c]; exact Nat.zero_le _
    have form : ∀ j, (if j = k then Spot.rod (i + 1) else .rod 0) = .rod (if j = k then i + 1 else 0) :=
      fun j => by by_cases c : j = k <;> simp [c]
    have rstay : ∀ j, Runs Alt (.inr j) (s1 (.inr j)) (s1 (.inr j)) := fun j => by
      rw [r1 j, form j]; exact ⟨⟨room j, room j⟩, .inl rfl⟩
    have sk : ∀ x, S x → x ≠ .inl k := fun x c (e : x = .inl k) => out (e ▸ c)
    have soff : ∀ x, S x → s0 x = .off := fun x c => take_in c
    have sl : ∀ x, S x → s1 x = s0 x := fun x c => if_neg (fun (e : x = .inr k) => rods k (e ▸ c))
    have keep : ∀ x, ¬ S x → s0 x ≠ .off := fun x c e => closed_in x ((take_out c).symm.trans e)
    have keep1 : ∀ x, ¬ S x → s1 x ≠ .off := fun x c => by
      by_cases e : x = .inr k
      · subst e; rw [r1 k, if_pos rfl]; exact fun z => Spot.noConfusion z
      · exact fun z => keep x c ((if_neg e : s1 x = s0 x).symm.trans z)
    refine ⟨s3, (((Play.rest (s := s0) ⟨soff, fun x c => keep x c.1⟩).next (t := s0) (u := s1) ?_ ?_).next
      (u := s2) ?_ ?_).next (u := s3) ?_ ?_, k3⟩
    · refine good_move g0 g1 (fun x => ?_) (fun x c => ⟨soff x c, (sl x c).trans (soff x c)⟩)
      cases x with
      | inl q => rw [l1 q]; exact stay q
      | inr j => rw [r0 j, r1 j, form j]; exact ⟨⟨Nat.zero_le _, room j⟩, .inr (.inl rfl)⟩
    · exact ⟨fun x c => (sl x c).trans (soff x c), fun x c => keep1 x c.1⟩
    · refine good_move g1 g2 (fun x => ?_)
        (fun x c => ⟨(sl x c).trans (soff x c), (o2 x (sk x c)).trans ((sl x c).trans (soff x c))⟩)
      cases x with
      | inl q =>
        by_cases c : q = k
        · subst c; rw [k2, l1 q, show s0 (.inl q) = .home from take_out out]; exact trivial
        · rw [o2 _ (fun e => c (Sum.inl.inj e)), l1 q]; exact stay q
      | inr j => rw [o2 _ (rr j)]; exact rstay j
    · exact ⟨fun x c => (o2 x (sk x c)).trans ((sl x c).trans (soff x c)),
        fun x c => (o2 x c.2) ▸ keep1 x c.1⟩
    · refine good_move g2 g3 (fun x => ?_)
        (fun x c => ⟨(o2 x (sk x c)).trans ((sl x c).trans (soff x c)),
          (o3 x (sk x c)).trans ((sl x c).trans (soff x c))⟩)
      cases x with
      | inl q =>
        by_cases c : q = k
        · subst c; rw [k2, k3]; exact trivial
        · rw [o2 _ (fun e => c (Sum.inl.inj e)), o3 _ (fun e => c (Sum.inl.inj e)), l1 q]; exact stay q
      | inr j => rw [o2 _ (rr j), o3 _ (rr j)]; exact rstay j
    · exact ⟨fun x c => (o3 x (sk x c)).trans ((sl x c).trans (soff x c)),
        fun x c => (o3 x c.2) ▸ keep1 x c.1⟩

/-- Rods never come off. -/
theorem rods_stay (Alt : Key → List (List Key)) {s t : Key ⊕ Key → Spot} {S K : Key ⊕ Key → Prop}
    (p : Play (cabinet Alt) S K s t) {j : Key} (a : s (.inr j) ≠ .off) : t (.inr j) ≠ .off := by
  induction p with
  | rest _ => exact a
  | @next t u _ m _ ih =>
    obtain ⟨m, ends, _, _⟩ := m
    obtain ⟨b1, b2, b3⟩ := ends (.inr j)
    intro e
    have b1' : (m (.inr j)).1 = t (.inr j) := b1
    have b2' : (m (.inr j)).2 = .off := b2.trans e
    have b3' : Runs Alt (.inr j) (m (.inr j)).1 (m (.inr j)).2 := b3
    rw [b1', b2'] at b3'
    cases c : t (.inr j) with
    | off => exact ih c
    | home => rw [c] at b3'; exact b3'.elim
    | half => rw [c] at b3'; exact b3'.elim
    | rod i => rw [c] at b3'; exact b3'.elim

/-- A finite antimatroid, given by its orders. The last element stands first. -/
structure Antimatroid (L : List Key → Prop) : Prop where
  nil : L []
  tail : ∀ {k l}, L (k :: l) → L l
  once : ∀ {k l}, L (k :: l) → k ∉ l
  more : ∀ {l m}, L l → L m → (∃ x, x ∈ m ∧ x ∉ l) → ∃ x, x ∈ m ∧ x ∉ l ∧ L (x :: l)

/-- Every finite antimatroid is the set of orders in which the keys of some cabinet come off. The
rods never come off. -/
theorem every_antimatroid (L : List Key → Prop) (am : Antimatroid L) (words : List (List Key))
    (finite : ∀ l, L l → l ∈ words) : ∃ Alt : Key → List (List Key),
      ∀ l : List (Key ⊕ Key), Order (cabinet Alt) closed l ↔ ∃ k, l = k.map .inl ∧ L k := by
  let Alt : Key → List (List Key) := fun k => words.filter (fun a => decide (L (k :: a)))
  have inAlt : ∀ k a, a ∈ Alt k ↔ L (k :: a) := fun k a =>
    ⟨fun i => of_decide_eq_true (List.mem_filter.1 i).2,
      fun o => List.mem_filter.2 ⟨finite a (am.tail o), decide_eq_true o⟩⟩
  have mem : ∀ (l : List Key) (q : Key), (Sum.inl q : Key ⊕ Key) ∈ l.map .inl ↔ q ∈ l := fun l q =>
    ⟨fun i => by obtain ⟨r, ir, e⟩ := List.mem_map.1 i; exact Sum.inl.inj e ▸ ir,
      fun i => List.mem_map.2 ⟨q, i, rfl⟩⟩
  have norod : ∀ (l : List Key) (j : Key), ¬ (Sum.inr j : Key ⊕ Key) ∈ l.map .inl := fun l j i => by
    obtain ⟨_, _, e⟩ := List.mem_map.1 i; exact Sum.noConfusion e
  refine ⟨Alt, fun l => ⟨fun o => ?_, ?_⟩⟩
  · induction o with
    | nil => exact ⟨[], rfl, am.nil⟩
    | @cons l p _ new n ih =>
      obtain ⟨k, e, lk⟩ := ih
      subst e
      cases p with
      | inr j =>
        obtain ⟨t, play, e⟩ := n
        refine absurd e (rods_stay Alt play ?_)
        rw [take_out (norod k j)]; exact closed_in _
      | inl p =>
        have pk : p ∉ k := fun i => new ((mem k p).2 i)
        obtain ⟨a, ia, sub⟩ := (next_iff Alt _ (norod k) p new).1 n
        have la := (inAlt p a).1 ia
        obtain ⟨x, ix, nx, lx⟩ := am.more lk la ⟨p, List.mem_cons_self _ _, pk⟩
        have e : x = p := (List.mem_cons.1 ix).resolve_right (fun i => nx ((mem k x).1 (sub x i)))
        subst e
        exact ⟨x :: k, rfl, lx⟩
  · rintro ⟨k, rfl, lk⟩
    induction k with
    | nil => exact .nil
    | cons p k ih =>
      have new : (Sum.inl p : Key ⊕ Key) ∉ k.map .inl := fun i => am.once lk ((mem k p).1 i)
      exact .cons (ih (am.tail lk)) new ((next_iff Alt _ (norod k) p new).2
        ⟨k, (inAlt p k).2 lk, fun q i => (mem k q).2 i⟩)

/-! ### Both assumptions are needed -/

/-- Plays of a puzzle given by its moves. -/
inductive Steps {A : Type} (R : A → A → Prop) : A → A → Prop
  | rest {a} : Steps R a a
  | next {a b c} : Steps R a b → R b c → Steps R a c

/-- A tool and a lid, `true` for in place. The tool goes in and out as it likes. The lid moves
only while the tool is in place before and after. -/
def Tool (s t : Bool × Bool) : Prop := s.2 = t.2 ∨ (s.1 = true ∧ t.1 = true)

/-- Every move can be reversed and both parts can come off. But once the tool is off it has to
go back in before the lid comes off. -/
theorem tool_returns : (∀ s t, Tool s t → Tool t s) ∧ Steps Tool (true, true) (false, true) ∧
    Steps Tool (true, true) (false, false) ∧
    ∀ t, Steps (fun s t => Tool s t ∧ t.1 = false) (false, true) t → t = (false, true) := by
  refine ⟨fun s t m => m.elim (fun e => .inl e.symm) (fun e => .inr ⟨e.2, e.1⟩),
    .next .rest (.inl rfl),
    .next (b := (true, false)) (.next .rest (.inr ⟨rfl, rfl⟩)) (.inl rfl), ?_⟩
  intro t p
  induction p with
  | rest => rfl
  | @next b c _ m ih =>
    subst ih
    rcases m.1 with e | e
    · exact Prod.ext m.2 e.symm
    · exact absurd e.1 (by decide)

/-- A catch and a lid. The first entry says that the catch has shut. It shuts at any time and
never opens. The second says that the lid is in place, and the lid moves while the catch is open. -/
def Catch (s t : Bool × Bool) : Prop :=
  (s.1 = false ∧ t.1 = true ∧ s.2 = t.2) ∨ (s.1 = false ∧ t.1 = false)

/-- The lid can come off at the start. After the catch has shut it never can. -/
theorem catch_traps : Steps Catch (false, true) (false, false) ∧ Steps Catch (false, true) (true, true) ∧
    ∀ t, Steps Catch (true, true) t → t = (true, true) := by
  refine ⟨.next .rest (.inr ⟨rfl, rfl⟩), .next .rest (.inl ⟨rfl, rfl, rfl⟩), fun t p => ?_⟩
  induction p with
  | rest => rfl
  | next _ m ih =>
    subst ih
    rcases m with e | e <;> exact absurd e.1 (by decide)

end TakeOrders
