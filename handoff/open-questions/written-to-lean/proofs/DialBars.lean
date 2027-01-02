-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BranchedTracks
/-!
How many straight bars it takes to stand in for a part on a graph, when every position of the
part has to be told to the other parts by single bars.

* `half_bound`: let a graph stay connected when any one vertex is removed. A machine of straight
  bars that satisfies the assumptions of Lemma 4 for this graph has at least half as many bars as
  the graph has vertices. This is Theorem 2 of the note.
* `half_bound_same`: the same bound from weaker assumptions. The machine only has to stand in for
  the part. The local conditions of Lemma 1 are not needed.
* `middle`: the reason. If one bar tells three vertices, then the one that it tells at the middle
  place separates the other two.
* `ring_bound`: a ring of n positions needs at least n/2 bars.
* `no_fixed_number`: for every k some ring needs more than k bars.
* `twoBarDial`: two bars with the places 0, 1, 2 and one post, which keeps them from both being
  at 1, satisfy the assumptions of Lemma 4 for the ring of four.
* `ring_four`: so the exact number for the ring of four is two.
* `row_does`, `ring_between`: the row of bars of StraightBars.lean satisfies the assumptions too.
  So n bars do for a graph with n vertices and no triangle, and for a ring of n >= 4 positions.
* `Dial.replaces`: what the assumptions are good for. Such bars can take the place of the part in
  every machine.

`Machine`, `Graph`, `Tight`, `Same` and `Listing` are those of StandIn.lean and
BranchedTracks.lean. `Bar K c` says that part `c` of `K` is a straight bar, with any number of
places. `Dial K G` holds the assumptions of Lemma 4. `K` reads the vertices and edges of `G` under
the five local conditions, every place of every bar demands certain vertices, and in every legal
pose these are exactly the vertex shown or the two ends of the edge shown. All bars of `K` are
counted, also those that never demand anything.

The note asks for a connected graph with at least two vertices. Both assumptions may be dropped.
"At least n/2" is written as n <= 2k.

Not covered: the exact number for rings with more than four positions, and machines that tell a
position only by several bars together. See research/universal/branched_tracks.md.
-/
namespace DialBars

open Tracks

variable {V C I X Y : Type}

/-! ## What is claimed -/

/-- Part `c` is a straight bar. Its positions are places on a line, and a step leads exactly to a
neighboring place. The number of places is not limited. -/
def Bar (K : Machine C) (c : C) : Prop :=
  ∃ place : K.At c → Nat, (∀ {a b}, place a = place b → a = b) ∧
    ∀ a b, K.near c a b ↔ (place b = place a + 1 ∨ place a = place b + 1)

/-- The straight bars of BranchedTracks.lean, which have at most four places, are bars. -/
theorem Bar.of_straight {K : Machine C} {c : C} : K.Straight c → Bar K c :=
  fun ⟨place, inj, near, _⟩ => ⟨place, inj, near⟩

/-- **The assumptions of Lemma 4.** The machine `K` stands in for a part on the graph `G`, and its
single parts tell where the part is.

* `shown`: the vertex or edge of `G` that a pose shows.
* `tight`: conditions 1 to 5 of Lemma 1 hold for this reading.
* `need`: the vertices that a position of a single part demands.
* `demand`: in a legal pose the demanded vertices are exactly the vertex shown or the two ends of
  the edge shown. -/
structure Dial (K : Machine C) (G : Graph V) where
  shown : (∀ c, K.At c) → V ⊕ G.E
  need : ∀ c, K.At c → V → Prop
  tight : Tight K.table G.split.track shown
  demand : ∀ q, K.table.ok q → ∀ v, (∃ c, need c (q c) v) ↔ G.ends (shown q) v

/-- Any two vertices in `S` are joined by a walk along edges that stays in `S`. -/
def Linked (G : Graph V) (S : V → Prop) : Prop :=
  ∀ u w, S u → S w → ∃ a, Walk (G.track.on S) u a w

/-- The graph stays connected when any one vertex is removed. -/
def NoCut (G : Graph V) : Prop := ∀ v, Linked G fun u => u ≠ v

/-- Some machine of `k` straight bars satisfies the assumptions of Lemma 4 for `G`. -/
def BarsDo (G : Graph V) (k : Nat) : Prop :=
  ∃ (C : Type) (K : Machine C) (bars : Listing C),
    bars.all.length = k ∧ (∀ c, Bar K c) ∧ Nonempty (Dial K G)

/-- The least number of straight bars for `G` is `k`. -/
def Fewest (G : Graph V) (k : Nat) : Prop := BarsDo G k ∧ ∀ m, BarsDo G m → k ≤ m

/-- A dial really can take the place of a part on `G` in every machine. This is `replace_part`. -/
theorem Dial.replaces {M : Machine I} {o : I} {G : Graph (M.At o)}
    (hG : ∀ a b, M.near o a b ↔ G.near a b) {K : Machine C} (d : Dial K G) :
    ∃ r, Same (M.replace o K d.need).table M.table r ∧
      (∀ p, r p o = G.round (d.shown fun c => p (.inr c))) ∧
      ∀ p (j : { j // j ≠ o }), r p j.1 = p (.inl j) :=
  replace_part hG d.tight d.need d.demand

/-! ## Three vertices on one bar -/

/-- A walk in `G` that avoids the vertex `v` is a walk through cells that do not have `v` as an end. -/
theorem cell_walk {G : Graph V} {v u w : V} {a : List V}
    (h : Walk (G.track.on fun x => x ≠ v) u a w) :
    ∃ c, Walk G.split.track (.inl u) c (.inl w) ∧ ∀ d, d ∈ c → ¬ G.ends d v := by
  induction h with
  | stop _ => exact ⟨[], .stop trivial, fun _ h => nomatch h⟩
  | @move u x w a hu m k ih =>
    have hu : u ≠ v := hu
    have hx : x ≠ v := k.first
    obtain ⟨c, k', out⟩ := ih
    obtain ⟨e, he⟩ := m
    have ends : ∀ t, G.ends (.inr e) t → t = u ∨ t = x := by
      intro t ht
      rcases ht with rfl | rfl <;> rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr h1
      · exact .inr h2
      · exact .inl h2
    have eu : G.ends (.inr e) u := he.elim (fun h => .inl h.1.symm) fun h => .inr h.2.symm
    have ex : G.ends (.inr e) x := he.elim (fun h => .inr h.2.symm) fun h => .inl h.1.symm
    refine ⟨.inr e :: .inl x :: c, .move trivial (G.split_near.2 ⟨u, e, eu, .inl ⟨rfl, rfl⟩⟩)
      (.move trivial (G.split_near.2 ⟨x, e, ex, .inr ⟨rfl, rfl⟩⟩) k'), ?_⟩
    intro d hd hv
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases ends v hv with e | e
      · exact hu e.symm
      · exact hx e.symm
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact hx (Eq.symm hv)
      · exact out d hd hv

/-- A bar that gets from below the place `k` to above it stands at `k` on the way. Everything that
holds for what the play shows holds at that moment. -/
theorem passes {K : Machine C} {r : (∀ c, K.At c) → Y} {b : C} {place : K.At b → Nat}
    (near : ∀ a c, K.near b a c → place c = place a + 1 ∨ place a = place c + 1)
    {Q : Y → Prop} {k : Nat} {x y : ∀ c, K.At c} {a : List (∀ c, K.At c)}
    (w : Walk K.table x a y) : Q (r x) → (∀ c, c ∈ seen r x a → Q c) →
      place (x b) < k → k < place (y b) →
      ∃ z, K.table.ok z ∧ Q (r z) ∧ place (z b) = k := by
  induction w with
  | stop _ => intro _ _ l l'; omega
  | @move x y z a _ m w ih =>
    intro hx hs l l'
    have hy : Q (r y) ∧ ∀ c, c ∈ seen r y a → Q c := by
      by_cases h : r y = r x
      · rw [seen_same h] at hs
        exact ⟨h ▸ hx, hs⟩
      · rw [seen_new h] at hs
        exact ⟨hs _ (List.mem_cons_self _ _), fun c hc => hs c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨i, t, rest⟩ := m
    have one : place (y b) ≤ place (x b) + 1 := by
      by_cases c : b = i
      · subst c
        have := near _ _ t
        omega
      · rw [rest b c]; omega
    by_cases c : place (y b) = k
    · exact ⟨y, w.first, hy.1, c⟩
    · exact ih hy.1 hy.2 (by omega) l'

/-- **Three vertices do not fit on one bar.** Let bar `b` demand `u`, `v` and `w` in poses that show
just these vertices. If its place for `v` lies between the other two, then `v` separates `u` from
`w`. -/
theorem middle {K : Machine C} {G : Graph V} {r : (∀ c, K.At c) → V ⊕ G.E}
    (S : Same K.table G.split.track r) {need : ∀ c, K.At c → V → Prop}
    (demand : ∀ q, K.table.ok q → ∀ v, (∃ c, need c (q c) v) → G.ends (r q) v)
    {b : C} {place : K.At b → Nat} (inj : ∀ {a c}, place a = place c → a = c)
    (near : ∀ a c, K.near b a c → place c = place a + 1 ∨ place a = place c + 1)
    {u v w : V} {p q : ∀ c, K.At c} {s : K.At b} (hp : K.table.ok p) (hq : K.table.ok q)
    (pu : r p = .inl u) (qw : r q = .inl w) (hs : need b s v)
    (l : place (p b) < place s) (l' : place s < place (q b)) (uv : u ≠ v) :
    ¬ ∃ a, Walk (G.track.on fun x => x ≠ v) u a w := by
  rintro ⟨a, h⟩
  obtain ⟨c, k, out⟩ := cell_walk h
  rw [← pu, ← qw] at k
  obtain ⟨t, walk, e⟩ := S.lift hp hq k
  obtain ⟨z, hz, far, hit⟩ := passes (r := r) near (Q := fun d => ¬ G.ends d v) walk
    (by rw [pu]; exact fun h => uv (Eq.symm h)) (by rw [e]; exact out) l l'
  exact far (demand z hz v ⟨b, by rw [inj hit]; exact hs⟩)

/-! ## Counting -/

/-- A list falls into the part with `P` and the part without. -/
theorem split_count (P : V → Bool) (l : List V) :
    l.length = (l.filter P).length + (l.filter fun v => !P v).length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases h : P v <;> simp only [List.filter_cons, h, List.length_cons, ih, Bool.not_true,
      Bool.not_false, if_true, if_false, Bool.false_eq_true] <;> omega

open Classical in
/-- If no three elements of a list share a value, there are at most twice as many elements as
values. -/
theorem two_each (f : V → C) : ∀ (cs : List C) (l : List V), l.Nodup → (∀ v, v ∈ l → f v ∈ cs) →
    (∀ u v w, u ≠ v → v ≠ w → u ≠ w → f u = f v → f v = f w → False) →
    l.length ≤ 2 * cs.length
  | [], l, _, into, _ => by
    cases l with
    | nil => exact Nat.le_refl _
    | cons v _ => exact nomatch into v (List.mem_cons_self _ _)
  | c :: cs, l, nd, into, three => by
    have rest := two_each f cs (l.filter fun v => !decide (f v = c)) (nd.filter _)
      (fun v h => by
        obtain ⟨h, k⟩ := List.mem_filter.1 h
        exact (List.mem_cons.1 (into v h)).resolve_left (by simpa using k)) three
    have here : (l.filter fun v => decide (f v = c)).length ≤ 2 := by
      have nd' := nd.filter fun v => decide (f v = c)
      have val : ∀ v, v ∈ (l.filter fun v => decide (f v = c)) → f v = c := fun v h =>
        of_decide_eq_true (List.mem_filter.1 h).2
      revert nd' val
      generalize (l.filter fun v => decide (f v = c)) = m
      intro nd' val
      match m, nd', val with
      | [], _, _ => exact Nat.zero_le _
      | [_], _, _ => exact Nat.le_succ _
      | [_, _], _, _ => exact Nat.le_refl _
      | x :: y :: z :: m, nd', val =>
        have n1 := List.nodup_cons.1 nd'
        have n2 := List.nodup_cons.1 n1.2
        have hx := val x (by simp)
        have hy := val y (by simp)
        have hz := val z (by simp)
        exact (three x y z (fun e => n1.1 (by simp [e])) (fun e => n2.1 (by simp [e]))
          (fun e => n1.1 (by simp [e])) (hx.trans hy.symm) (hy.trans hz.symm)).elim
    have all := split_count (fun v => decide (f v = c)) l
    rw [List.length_cons]
    omega

/-! ## The bound -/

/-- The bound under weaker assumptions. It is enough that the machine stands in for the part, not
that the five local conditions hold, and that a demanded vertex is an end of what is shown and a
vertex that is shown is demanded. -/
theorem half_bound_same {K : Machine C} {G : Graph V} (firm : NoCut G) (bar : ∀ c, Bar K c)
    (positions : Listing V) (bars : Listing C) {r : (∀ c, K.At c) → V ⊕ G.E}
    (S : Same K.table G.split.track r) {need : ∀ c, K.At c → V → Prop}
    (demand : ∀ q, K.table.ok q → ∀ v, (∃ c, need c (q c) v) → G.ends (r q) v)
    (told : ∀ q, K.table.ok q → ∀ v, r q = .inl v → ∃ c, need c (q c) v) :
    positions.all.length ≤ 2 * bars.all.length := by
  -- a pose over every vertex and a bar that tells this vertex there
  have pick : ∀ v, ∃ b : C, ∃ q, K.table.ok q ∧ r q = .inl v ∧ need b (q b) v := by
    intro v
    obtain ⟨q, hq, e⟩ := S.fill (.inl v) trivial
    obtain ⟨b, h⟩ := told q hq v e
    exact ⟨b, q, hq, e, h⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  refine two_each f bars.all positions.all positions.nodup (fun v _ => bars.complete _) ?_
  intro u v w uv vw uw e1 e2
  obtain ⟨pu, ou, su, nu⟩ := hf u
  obtain ⟨pv, ov, sv, nv⟩ := hf v
  obtain ⟨pw, ow, sw, nw⟩ := hf w
  rw [e1, e2] at nu
  rw [e2] at nv
  obtain ⟨place, inj, near⟩ := bar (f w)
  -- different vertices are told at different places
  have apart : ∀ {x y : V} {p q : ∀ c, K.At c}, x ≠ y → K.table.ok q → r q = .inl y →
      need (f w) (p (f w)) x → place (p (f w)) ≠ place (q (f w)) := by
    intro x y p q ne hq sq np h
    have := demand q hq x ⟨f w, inj h ▸ np⟩
    rw [sq] at this
    exact ne this
  have key : ∀ {x y z : V} {p q s : ∀ c, K.At c}, K.table.ok p → K.table.ok q → r p = .inl x →
      r q = .inl z → need (f w) (s (f w)) y → x ≠ y → z ≠ y →
      ¬ (place (p (f w)) < place (s (f w)) ∧ place (s (f w)) < place (q (f w))) := by
    intro x y z p q s hp hq sp sq ns xy zy h
    exact middle S demand inj (fun a c h => (near a c).1 h) hp hq sp sq ns h.1 h.2 xy
      (firm y x z xy zy)
  have d1 := apart uv ov sv nu
  have d2 := apart vw ow sw nv
  have d3 := apart uw ow sw nu
  have a1 := key ou ow su sw nv uv (Ne.symm vw)
  have a2 := key ow ou sw su nv (Ne.symm vw) uv
  have a3 := key ov ow sv sw nu (Ne.symm uv) (Ne.symm uw)
  have a4 := key ow ov sw sv nu (Ne.symm uw) (Ne.symm uv)
  have a5 := key ou ov su sv nw uw vw
  have a6 := key ov ou sv su nw vw uw
  omega

/-- **Theorem 2.** Let `G` stay connected when any one vertex is removed. A machine of straight
bars that satisfies the assumptions of Lemma 4 for `G` has at least half as many bars as `G` has
vertices. -/
theorem half_bound {K : Machine C} {G : Graph V} (firm : NoCut G) (bar : ∀ c, Bar K c)
    (positions : Listing V) (bars : Listing C) (d : Dial K G) :
    positions.all.length ≤ 2 * bars.all.length :=
  half_bound_same firm bar positions bars d.tight.same (fun q hq v => (d.demand q hq v).1)
    fun q hq v e => (d.demand q hq v).2 (by rw [e]; exact rfl)

/-- The bound for the number of bars alone. -/
theorem BarsDo.half {G : Graph V} (firm : NoCut G) (positions : Listing V) {k : Nat}
    (h : BarsDo G k) : positions.all.length ≤ 2 * k := by
  obtain ⟨C, K, bars, rfl, bar, ⟨d⟩⟩ := h
  exact half_bound firm bar positions bars d

/-! ## Rings -/

/-- The position after `i` on a ring. After the last position comes position 0. -/
def next {n : Nat} (i : Fin n) : Fin n :=
  if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, by have := i.2; omega⟩

theorem next_val {n : Nat} (i : Fin n) : (i.1 + 1 < n ∧ (next i).1 = i.1 + 1) ∨
    (i.1 + 1 = n ∧ (next i).1 = 0) := by
  have := i.2
  unfold next
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

/-- **The ring of `n` positions.** Edge `i` joins position `i` and the next one. A ring without
double edges has at least three positions. -/
def ring (n : Nat) (h : 3 ≤ n) : Graph (Fin n) where
  E := Fin n
  tail i := i
  head := next
  proper i e := by
    have e : i = next i := e
    have := next_val i
    have := congrArg Fin.val e
    omega
  single i j e := by
    have a := next_val i
    have b := next_val j
    rcases e with ⟨e, _⟩ | ⟨e, e'⟩
    · exact e
    · have e : i = next j := e
      have e' : next i = j := e'
      omega

theorem ring_near {n : Nat} {h : 3 ≤ n} {u v : Fin n} :
    (ring n h).near u v ↔ v = next u ∨ u = next v := by
  constructor
  · rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have h1 : e = u := h1
      have h2 : next e = v := h2
      exact .inl (by rw [← h2, h1])
    · have h1 : e = v := h1
      have h2 : next e = u := h2
      exact .inr (by rw [← h2, h1])
  · rintro (rfl | rfl)
    · exact ⟨u, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, .inr ⟨rfl, rfl⟩⟩

/-- All positions of a ring, each once. -/
def places : ∀ n, List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (places n).map Fin.succ

/-- The positions of a ring as a list. -/
def positions (n : Nat) : Listing (Fin n) where
  all := places n
  nodup := by
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      refine List.nodup_cons.2 ⟨fun h => ?_, nodup_map (fun _ _ => Fin.succ_inj.1) ih⟩
      obtain ⟨i, _, e⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero i e
  complete := by
    induction n with
    | zero => exact fun i => i.elim0
    | succ n ih =>
      intro i
      cases i using Fin.cases with
      | zero => exact List.mem_cons_self _ _
      | succ i => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, ih i, rfl⟩)

theorem positions_length (n : Nat) : (positions n).all.length = n := by
  show (places n).length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [places, List.length_cons, List.length_map, ih]

/-- A ring stays connected when one position is removed. -/
theorem ring_noCut (n : Nat) (h : 3 ≤ n) : NoCut (ring n h) := by
  intro v
  -- from the position after `v` a player can walk on to every other position
  have on : ∀ k (u : Fin n), k + 1 < n → (v.1 + k + 1 = u.1 ∨ v.1 + k + 1 = u.1 + n) →
      ∃ a, Walk ((ring n h).track.on fun x => x ≠ v) (next v) a u := by
    intro k
    induction k with
    | zero =>
      intro u _ e
      have a := next_val v
      have : next v = u := Fin.ext (by have := u.2; omega)
      refine ⟨[], this ▸ .stop fun z => ?_⟩
      have := congrArg Fin.val z
      omega
    | succ k ih =>
      intro u lt e
      have lu := u.2
      have lv := v.2
      obtain ⟨t, ht⟩ : ∃ t : Fin n, (u.1 = 0 ∧ t.1 + 1 = n) ∨ (u.1 ≠ 0 ∧ t.1 + 1 = u.1) := by
        by_cases z : u.1 = 0
        · exact ⟨⟨n - 1, by omega⟩, .inl ⟨z, by show n - 1 + 1 = n; omega⟩⟩
        · exact ⟨⟨u.1 - 1, by omega⟩, .inr ⟨z, by show u.1 - 1 + 1 = u.1; omega⟩⟩
      obtain ⟨a, w⟩ := ih t (by omega) (by omega)
      have tu : u = next t := Fin.ext (by have := next_val t; omega)
      have uv : u ≠ v := fun z => by
        have := congrArg Fin.val z
        omega
      exact ⟨_, w.append (.move w.last (ring_near.2 (.inl tu)) (.stop uv))⟩
  have all : ∀ u, u ≠ v → ∃ a, Walk ((ring n h).track.on fun x => x ≠ v) (next v) a u := by
    intro u ne
    have lu := u.2
    have lv := v.2
    have : u.1 ≠ v.1 := fun e => ne (Fin.ext e)
    by_cases c : v.1 < u.1
    · exact on (u.1 - v.1 - 1) u (by omega) (by omega)
    · exact on (u.1 + n - v.1 - 1) u (by omega) (by omega)
  intro u w hu hw
  obtain ⟨a, ha⟩ := all u hu
  obtain ⟨b, hb⟩ := all w hw
  obtain ⟨c, hc, _⟩ := ha.reverse
  exact ⟨_, hc.append hb⟩

/-- **Rings.** Straight bars that satisfy the assumptions of Lemma 4 for a ring of `n` positions
number at least `n/2`. -/
theorem ring_bound (n : Nat) (h : 3 ≤ n) {k : Nat} (b : BarsDo (ring n h) k) : n ≤ 2 * k := by
  have := b.half (ring_noCut n h) (positions n)
  rwa [positions_length] at this

/-- **No fixed number of bars is enough for all rings.** -/
theorem no_fixed_number (k : Nat) : ∃ n h, ∀ m, BarsDo (ring n h) m → k < m :=
  ⟨2 * k + 3, by omega, fun m b => by have := ring_bound _ _ b; omega⟩

/-! ## The assumptions can be met -/

/-- The row of bars of StraightBars.lean satisfies the assumptions of Lemma 4. So `n` bars do for
every graph with `n` vertices and no triangle. -/
theorem row_does {G : Graph V} (free : G.NoTriangle) (positions : Listing V)
    (pos : 0 < positions.all.length) : BarsDo G positions.all.length := by
  let n := positions.numbering
  obtain ⟨w0, _⟩ := n.onto 0 pos
  have T := Row.tight (H := G) (n := n) pos free w0
  rw [← Row.machine_table] at T
  refine ⟨V, Row.machine G n, positions, rfl, fun c => ⟨fun a => a, fun h => h,
    fun _ _ => Iff.rfl⟩, ⟨⟨_, fun c a v => a = Row.top n c ∧ v = c, T, ?_⟩⟩⟩
  intro q hq v
  rw [Row.machine_table] at hq
  rw [← Row.read_spec pos free w0 hq v]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨v, h, rfl⟩⟩

theorem ring_free {n : Nat} (h : 4 ≤ n) : (ring n (by omega)).NoTriangle := by
  intro u v w a b c
  have a := ring_near.1 a
  have b := ring_near.1 b
  have c := ring_near.1 c
  have nu := next_val u
  have nv := next_val v
  have nw := next_val w
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> omega

/-- **What is known for a ring of `n` positions.** From four positions on, `n` bars do, and fewer
than `n/2` bars do not. -/
theorem ring_between {n : Nat} (h : 4 ≤ n) : BarsDo (ring n (by omega)) n ∧
    ∀ m, BarsDo (ring n (by omega)) m → n ≤ 2 * m := by
  refine ⟨?_, fun _ b => ring_bound _ _ b⟩
  have := row_does (ring_free h) (positions n) (by rw [positions_length]; omega)
  rwa [positions_length] at this

/-! ## The dial made of two bars -/

/-- **Two bars and one post.** Both bars have the places 0, 1 and 2. The post keeps them from both
being at 1. Nothing else is forbidden. -/
def twoBars : Machine Bool where
  At _ := Fin 3
  near _ a b := b.1 = a.1 + 1 ∨ a.1 = b.1 + 1
  fits i j a b := i ≠ j → ¬ (a = (1 : Fin 3) ∧ b = (1 : Fin 3))
  sym _ _ _ h := h.symm
  irr _ _ h := by omega

/-- The legal poses are all pairs of places but one. -/
theorem twoBars_ok (q : ∀ c, twoBars.At c) :
    twoBars.table.ok q ↔ ¬ (q false = (1 : Fin 3) ∧ q true = (1 : Fin 3)) := by
  constructor
  · intro h
    exact h false true (by decide)
  · rintro h (_ | _) (_ | _) ne
    · exact absurd rfl ne
    · exact h
    · exact fun k => h ⟨k.2, k.1⟩
    · exact absurd rfl ne

/-- The position or step of the dial that is shown when the first bar is at `x` and the second at
`y`. The pair (1, 1) is not legal and its entry means nothing. -/
def face : Fin 3 → Fin 3 → Fin 4 ⊕ Fin 4
  | 0, 1 => .inl 0
  | 0, 2 => .inr 0
  | 1, 2 => .inl 1
  | 2, 2 => .inr 1
  | 2, 1 => .inl 2
  | 2, 0 => .inr 2
  | 1, 0 => .inl 3
  | 0, 0 => .inr 3
  | 1, 1 => .inl 0

/-- The position that a place tells. The first bar tells 0 and 2 at its two ends, the second bar
tells 3 and 1. In the middle both tell nothing. -/
def tells : Bool → Fin 3 → Option (Fin 4)
  | false, 0 => some 0
  | false, 2 => some 2
  | true, 0 => some 3
  | true, 2 => some 1
  | _, 1 => none

/-- A position and a step that begins or ends there. -/
def touch : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → Bool
  | .inl v, .inr e => v == e || v == next e
  | .inr e, .inl v => v == e || v == next e
  | _, _ => false

theorem touch_iff {c d : Fin 4 ⊕ (ring 4 (by decide)).E} :
    (ring 4 (by decide)).split.near c d ↔ touch c d = true := by
  rw [Graph.split_near]
  constructor
  · rintro ⟨v, e, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · show (v == e || v == next e) = true
      have h : v = e ∨ v = next e := h
      simpa using h
    · show (v == e || v == next e) = true
      have h : v = e ∨ v = next e := h
      simpa using h
  · intro h
    rcases c with v | e <;> rcases d with w | f
    · cases h
    · have h : (v == f || v == next f) = true := h
      exact ⟨v, f, by simpa using h, .inl ⟨rfl, rfl⟩⟩
    · have h : (w == e || w == next e) = true := h
      exact ⟨w, e, by simpa using h, .inr ⟨rfl, rfl⟩⟩
    · cases h

/-- A reading that is one to one on legal poses, when neither side has a legal square. -/
theorem exact_tight {A : Table X} {B : Table Y} {f : X → Y} (fit : ∀ {x}, A.ok x → B.ok (f x))
    (one : ∀ {x x'}, A.ok x → A.ok x' → f x = f x' → x = x')
    (onto : ∀ y, B.ok y → ∃ x, A.ok x ∧ f x = y)
    (step : ∀ {x y}, A.ok x → A.ok y → (A.step x y ↔ B.step (f x) (f y)))
    (flat : ∀ {x y z u}, A.ok x → A.ok y → A.ok z → A.ok u → ¬ A.square x y z u)
    (flat' : ∀ {x y z u}, ¬ B.square x y z u) : Tight A B f where
  fit := fit
  move h k m := .inr ((step h k).1 m)
  down h1 h2 h3 h4 q := absurd q (flat h1 h2 h3 h4)
  fiber y h := by
    obtain ⟨x, hx, e⟩ := onto y h
    exact .point (t := x) ⟨hx, e⟩ fun z hz => one hz.1 hx (hz.2.trans e.symm)
  edge {y y'} h h' m := by
    obtain ⟨x, hx, rfl⟩ := onto y h
    obtain ⟨x', hx', rfl⟩ := onto y' h'
    exact ⟨x, x', ⟨hx, rfl⟩, ⟨hx', rfl⟩, (step hx hx').2 m⟩
  ladder _ c d := by
    obtain rfl := one c.start.1 d.start.1 (c.start.2.trans d.start.2.symm)
    obtain rfl := one c.stop.1 d.stop.1 (c.stop.2.trans d.stop.2.symm)
    exact .refl c
  up _ _ _ _ q := absurd q flat'

theorem faces_one : ∀ a b c d : Fin 3, ¬ (a = 1 ∧ b = 1) → ¬ (c = 1 ∧ d = 1) →
    face a b = face c d → a = c ∧ b = d := by decide

/-- The places of the two bars when a position or a step is shown. -/
def pose : Fin 4 ⊕ Fin 4 → Fin 3 × Fin 3
  | .inl 0 => (0, 1)
  | .inr 0 => (0, 2)
  | .inl 1 => (1, 2)
  | .inr 1 => (2, 2)
  | .inl 2 => (2, 1)
  | .inr 2 => (2, 0)
  | .inl 3 => (1, 0)
  | .inr 3 => (0, 0)

theorem faces_onto (c : Fin 4 ⊕ Fin 4) :
    ¬ ((pose c).1 = 1 ∧ (pose c).2 = 1) ∧ face (pose c).1 (pose c).2 = c := by
  cases c with
  | inl v => revert v; decide
  | inr v => revert v; decide

theorem faces_step : ∀ a b c d : Fin 3, ¬ (a = 1 ∧ b = 1) → ¬ (c = 1 ∧ d = 1) →
    (((c.1 = a.1 + 1 ∨ a.1 = c.1 + 1) ∧ d = b) ∨ ((d.1 = b.1 + 1 ∨ b.1 = d.1 + 1) ∧ c = a) ↔
      touch (face a b) (face c d) = true) := by decide

theorem faces_tell : ∀ a b : Fin 3, ¬ (a = 1 ∧ b = 1) → ∀ v u : Fin 4,
    (face a b = .inl u → (tells false a = some v ∨ tells true b = some v ↔ v = u)) ∧
    (face a b = .inr u → (tells false a = some v ∨ tells true b = some v ↔
      v = u ∨ v = next u)) := by decide

/-- The reading of the two bars. -/
def dialFace (q : ∀ c, twoBars.At c) : Fin 4 ⊕ (ring 4 (by decide)).E := face (q false) (q true)

theorem twoBars_tight :
    Tight twoBars.table (ring 4 (by decide)).split.track dialFace := by
  refine exact_tight (fun _ => trivial) ?_ ?_ ?_ ?_ (fun h => h)
  · intro p q hp hq e
    obtain ⟨h1, h2⟩ := faces_one _ _ _ _ ((twoBars_ok p).1 hp) ((twoBars_ok q).1 hq) e
    funext c
    cases c
    · exact h1
    · exact h2
  · intro c _
    obtain ⟨h1, h2⟩ := faces_onto c
    exact ⟨fun | false => (pose c).1 | true => (pose c).2, (twoBars_ok _).2 h1, h2⟩
  · intro p q hp hq
    refine Iff.trans ?_ ((faces_step _ _ _ _ ((twoBars_ok p).1 hp) ((twoBars_ok q).1 hq)).trans
      touch_iff.symm)
    constructor
    · rintro ⟨_ | _, m, rest⟩
      · exact .inl ⟨m, rest true (by decide)⟩
      · exact .inr ⟨m, rest false (by decide)⟩
    · rintro (⟨m, e⟩ | ⟨m, e⟩)
      · exact ⟨false, m, fun c ne => by cases c; exact absurd rfl ne; exact e⟩
      · exact ⟨true, m, fun c ne => by cases c; exact e; exact absurd rfl ne⟩
  · -- a square of pairs of places has a corner at which both bars are at 1
    intro x y z u hx hy hz hu
    have hx := (twoBars_ok x).1 hx
    have hy := (twoBars_ok y).1 hy
    have hz := (twoBars_ok z).1 hz
    have hu := (twoBars_ok u).1 hu
    have key : ∀ a b a' b' : Fin 3, (a'.1 = a.1 + 1 ∨ a.1 = a'.1 + 1) →
        (b'.1 = b.1 + 1 ∨ b.1 = b'.1 + 1) → ¬ (a = 1 ∧ b = 1) → ¬ (a' = 1 ∧ b = 1) →
        ¬ (a' = 1 ∧ b' = 1) → ¬ (a = 1 ∧ b' = 1) → False := by
      intro a b a' b' _ _ _ _ _ _
      omega
    rintro ⟨i, j, ne, m1, m2, m3, m4⟩
    cases i <;> cases j
    · exact ne rfl
    · have e1 : y true = x true := m1.2 true (by decide)
      have e2 : z false = y false := m2.2 false (by decide)
      have e3 : u false = x false := m3.2 false (by decide)
      have e4 : z true = u true := m4.2 true (by decide)
      exact key (x false) (x true) (y false) (u true) m1.1 m3.1 hx (e1 ▸ hy)
        (by rw [← e2, ← e4]; exact hz) (e3 ▸ hu)
    · have e1 : y false = x false := m1.2 false (by decide)
      have e2 : z true = y true := m2.2 true (by decide)
      have e3 : u true = x true := m3.2 true (by decide)
      have e4 : z false = u false := m4.2 false (by decide)
      exact key (x false) (x true) (u false) (y true) m3.1 m1.1 hx (e3 ▸ hu)
        (by rw [← e2, ← e4]; exact hz) (e1 ▸ hy)
    · exact ne rfl

/-- **The dial of four positions.** The two bars satisfy the assumptions of Lemma 4 for the ring of
four. The first bar tells the positions 0 and 2, the second tells 3 and 1. -/
def twoBarDial : Dial twoBars (ring 4 (by decide)) where
  shown := dialFace
  need c a v := tells c a = some v
  tight := twoBars_tight
  demand q hq v := by
    have h := faces_tell _ _ ((twoBars_ok q).1 hq) v
    have split : (∃ c, tells c (q c) = some v) ↔
        (tells false (q false) = some v ∨ tells true (q true) = some v) :=
      ⟨fun ⟨c, k⟩ => by cases c; exact .inl k; exact .inr k,
        fun k => k.elim (fun k => ⟨false, k⟩) fun k => ⟨true, k⟩⟩
    refine split.trans ?_
    show _ ↔ (ring 4 (by decide)).ends (face (q false) (q true)) v
    cases e : face (q false) (q true) with
    | inl u => exact (h u).1 e
    | inr u => exact (h u).2 e

theorem twoBars_bar (c : Bool) : Bar twoBars c :=
  ⟨fun a => Fin.val (n := 3) a, fun h => Fin.ext h, fun _ _ => Iff.rfl⟩

/-- The two bars as a list. -/
def bothBars : Listing Bool := ⟨[false, true], by decide, fun c => by cases c <;> decide⟩

/-- **The exact number for the ring of four is two.** -/
theorem ring_four : Fewest (ring 4 (by decide)) 2 :=
  ⟨⟨Bool, twoBars, bothBars, rfl, twoBars_bar, ⟨twoBarDial⟩⟩, fun _ b => by
    have := ring_bound 4 (by decide) b; omega⟩


end DialBars
