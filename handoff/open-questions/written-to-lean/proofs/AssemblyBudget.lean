-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import StepGraphs
/-!
Eight plaques: a puzzle that three free seats solve, while changing one solution into the other
needs six.

Eight two-sided plaques lie on a board with two rows and four columns, all with the light face up.
Plaques in seats that share an edge must show the same face. One stroke lifts a plaque, or puts a
lifted plaque back in its own seat with either face up. At most K plaques may be out at the same
time. The goal is to have all dark faces up. One script does this from left to right, its mirror
image from right to left.

* `three_enough`, `two_not_enough`: both scripts need 16 strokes and three free seats. With two free
  seats nobody reaches the goal.
* `five_not_enough`: with five free seats the one script cannot be changed into the other by
  exchanging neighboring strokes on different seats and by inserting or removing a stroke and its
  undo. Every script on the way would have to be legal.
* `six_enough`, `exchange_iff`: with six free seats it can. So six is the exact number.
* `score_same`: the reason. Add 1 when the board goes from no dark plaque to one in the left half,
  and subtract 1 on the way back. With five free seats no change of a script changes this sum,
  because two seats in different halves and their neighbors are at least six seats. The two scripts
  have the sums 1 and 0.
* `loop_stays`: the first script followed by the second one played backwards is a closed play. With
  five free seats its repetitions are all different, whatever changes are made.
* `sweeps_legal`, `sweeps_exchange`: on every panel with m rows and any number of columns both sweeps
  need at most m+1 free seats, and 2m+2 free seats are enough to change one into the other.

What the words mean. A `Board` gives every seat one of `light`, `out` and `dark`. `Legal P K b` says
that seated neighbors of the panel `P` agree and at most `K` plaques are out. `Stroke` is one stroke.
`Play` and `Homotopic` are those of StepGraphs.lean: a play is the list of the arrangements it enters,
and two plays are homotopic if they become equal by inserting or removing a step that is undone at
once, and by going around a square of four legal arrangements the other way. In this puzzle a square
with four different corners is an exchange of two strokes on different seats
(`square_is_exchange`). Seats are counted from 0, down each column and column by column, so they are the numbers of the note minus 1.

Not covered: the shape of the plaques and all continuous motions, the exact number for long panels
with m rows, the boards with a missing seat, several panels with a common allowance, and the easier
question in which only the order of the dark placements is edited.

Needs StepGraphs.lean. See research/puzzles/assembly_budget.md.
-/

namespace AssemblyBudget

open StepGraphs

/-! ## Plaques on seats -/

/-- A plaque lies in its seat with the light or with the dark face up, or it is out. -/
inductive Face where
  | light
  | out
  | dark
deriving DecidableEq, Repr

open Face

/-- A panel: its seats, and which seats share an edge. -/
structure Panel where
  seats : List Nat
  adj : Nat → Nat → Bool
  nodup : seats.Nodup
  symm : ∀ i j, adj i j = adj j i

/-- The position of every plaque. -/
abbrev Board := Nat → Face

/-- The plaque of seat `i` changes to `f`. -/
def put (b : Board) (i : Nat) (f : Face) : Board := fun j => if j = i then f else b j

/-- The number of plaques that are out. -/
def outs (P : Panel) (b : Board) : Nat := P.seats.countP fun i => b i == out

/-- Occupied seats that share an edge show the same face. -/
def Agree (P : Panel) (b : Board) : Prop :=
  ∀ i, i ∈ P.seats → ∀ j, j ∈ P.seats → P.adj i j = true → b i = light → b j ≠ dark

/-- A legal arrangement with at most `K` plaques out. -/
def Legal (P : Panel) (K : Nat) (b : Board) : Prop := Agree P b ∧ outs P b ≤ K

/-- The plaque of a seat can change to `f`: it goes out, or it comes back from outside. -/
def Can (P : Panel) (b : Board) (i : Nat) (f : Face) : Prop :=
  i ∈ P.seats ∧ ((b i = out ∧ f ≠ out) ∨ (b i ≠ out ∧ f = out))

/-- One stroke lifts one plaque, or puts a lifted plaque back in its own seat with either face up. -/
def Stroke (P : Panel) (a b : Board) : Prop := ∃ i f, Can P a i f ∧ b = put a i f

/-- A script is a list of strokes: a seat and the new position of its plaque. -/
abbrev Script := List (Nat × Face)

/-- The arrangements that a script passes through, and the last one. -/
def run : Board → Script → List Board
  | _, [] => []
  | b, s :: w => put b s.1 s.2 :: run (put b s.1 s.2) w
def after : Board → Script → Board
  | b, [] => b
  | b, s :: w => after (put b s.1 s.2) w

/-- Lift the plaques of a list, in this order. -/
def lifts (L : List Nat) : Script := L.map fun u => (u,out)

/-- The arrangement after these lifts. -/
def raise (b : Board) (L : List Nat) : Board := fun j => if j ∈ L then out else b j

section
variable {P : Panel} {K : Nat} {a b c : Board} {i j x y : Nat} {f g : Face} {L L' : List Nat}
  {u v w : Script}

theorem put_same (b : Board) (i : Nat) (f : Face) : put b i f i = f := by simp [put]
theorem put_other (h : j ≠ i) (b : Board) (f : Face) : put b i f j = b j := by simp [put, h]
theorem put_comm (h : i ≠ j) (b : Board) (f g : Face) :
    put (put b i f) j g = put (put b j g) i f := by
  funext k
  by_cases h1 : k = i
  · subst h1; rw [put_other h, put_same, put_same]
  · by_cases h2 : k = j
    · subst h2; rw [put_same, put_other h1, put_same]
    · rw [put_other h2, put_other h1, put_other h1, put_other h2]

theorem run_append : ∀ (u : Script) (b : Board), run b (u ++ v) = run b u ++ run (after b u) v
  | [], _ => rfl
  | s :: u, b => by
    show _ :: run _ (u ++ v) = _
    rw [run_append u]; rfl
theorem after_append : ∀ (u : Script) (b : Board), after b (u ++ v) = after (after b u) v
  | [], _ => rfl
  | _ :: u, _ => after_append u _

/-! ### Counting -/

theorem count_change {p q : Nat → Bool} {i : Nat} (hp : p i = true) (hq : q i = false)
    (h : ∀ j, j ≠ i → p j = q j) : ∀ {S : List Nat}, S.Nodup → i ∈ S →
    S.countP p = S.countP q + 1
  | s :: S, hn, hi => by
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    by_cases e : s = i
    · subst e
      have : S.countP p = S.countP q := List.countP_congr fun j hj => by
        rw [h j (by rintro rfl; exact h1 hj)]
      rw [List.countP_cons_of_pos _ _ hp, List.countP_cons_of_neg _ _ (by simp [hq]), this]
    · have hi' : i ∈ S := by rcases List.mem_cons.mp hi with h3 | h3
                             · exact absurd h3.symm e
                             · exact h3
      have := count_change hp hq h h2 hi'
      rw [List.countP_cons, List.countP_cons, this, h s e]; omega

theorem outs_lift (hi : i ∈ P.seats) (h : b i ≠ out) : outs P (put b i out) = outs P b + 1 :=
  count_change (by simp [put_same]) (by simpa using h)
    (fun j hj => by rw [put_other hj]) P.nodup hi

theorem outs_drop (hi : i ∈ P.seats) (h : b i = out) (hf : f ≠ out) :
    outs P b = outs P (put b i f) + 1 :=
  count_change (by simp [h]) (by simpa [put_same] using hf)
    (fun j hj => by rw [put_other hj]) P.nodup hi

theorem Agree.lift (h : Agree P b) (i : Nat) : Agree P (put b i out) := by
  intro j hj k hk e h1 h2
  have n1 : j ≠ i := by rintro rfl; rw [put_same] at h1; exact absurd h1 (by decide)
  have n2 : k ≠ i := by rintro rfl; rw [put_same] at h2; exact absurd h2 (by decide)
  rw [put_other n1] at h1
  rw [put_other n2] at h2
  exact h j hj k hk e h1 h2

/-- Seat `i` may take the dark face: no neighbor lies with the light face up. -/
theorem Agree.place (h : Agree P b) (hi : ∀ j, j ∈ P.seats → P.adj i j = true → b j ≠ light) :
    Agree P (put b i dark) := by
  intro j hj k hk e h1 h2
  have n1 : j ≠ i := by rintro rfl; rw [put_same] at h1; exact absurd h1 (by decide)
  rw [put_other n1] at h1
  by_cases n2 : k = i
  · subst n2; exact hi j hj (by rw [P.symm]; exact e) h1
  · rw [put_other n2] at h2; exact h j hj k hk e h1 h2

/-! ### Exchanging strokes -/

theorem Can.keep (h : Can P b j g) (hij : j ≠ i) (f : Face) : Can P (put b i f) j g := by
  unfold Can; rw [put_other hij]; exact h

/-- Two strokes on different seats can be exchanged if all four arrangements are legal. -/
theorem exchange (hij : i ≠ j) (h1 : Can P b i f) (h2 : Can P b j g) (l1 : Legal P K (put b i f))
    (l2 : Legal P K (put b j g)) (l3 : Legal P K (put (put b i f) j g)) (w : Script) :
    Homotopic (Stroke P) (Legal P K) b (run b ((i,f) :: (j,g) :: w)) (run b ((j,g) :: (i,f) :: w)) := by
  show Homotopic _ _ b (put b i f :: put (put b i f) j g :: run _ w)
    (put b j g :: put (put b j g) i f :: run _ w)
  rw [← put_comm hij]
  exact .square _ l1 l3 l2 ⟨i,f,h1,rfl⟩ ⟨j,g,h2.keep hij.symm f,rfl⟩ ⟨j,g,h2,rfl⟩
    ⟨i,f,h1.keep hij g,put_comm hij b f g⟩

/-- The plaques of the list `L` lie in different seats with the light face up, and there is room to
lift them all. -/
structure Ready (P : Panel) (K : Nat) (b : Board) (L : List Nat) : Prop where
  agree : Agree P b
  nodup : L.Nodup
  light : ∀ u, u ∈ L → u ∈ P.seats ∧ b u = Face.light
  room : outs P b + L.length ≤ K

theorem Ready.can (h : Ready P K b (x :: L)) : Can P b x out :=
  ⟨(h.light x (.head _)).1, .inr ⟨by rw [(h.light x (.head _)).2]; decide,rfl⟩⟩

theorem Ready.legal (h : Ready P K b L) : Legal P K b := ⟨h.agree,by have := h.room; omega⟩

theorem Ready.next (h : Ready P K b (x :: L)) : Ready P K (put b x out) L := by
  obtain ⟨h1,h2⟩ := List.nodup_cons.mp h.nodup
  refine ⟨h.agree.lift x,h2,fun u hu => ?_,?_⟩
  · have := h.light u (.tail _ hu)
    rw [put_other (by rintro rfl; exact h1 hu)]; exact this
  · have hx := h.light x (.head _)
    have := h.room
    rw [outs_lift hx.1 (by rw [hx.2]; decide)]
    simp only [List.length_cons] at this; omega

theorem after_lifts : ∀ (L : List Nat) (b : Board), after b (lifts L) = raise b L
  | [], b => by funext j; simp [lifts, after, raise]
  | x :: L, b => by
    show after (put b x out) (lifts L) = _
    rw [after_lifts L]
    funext j
    by_cases h : j ∈ L
    · simp [raise, h]
    · by_cases h1 : j = x
      · subst h1; simp [raise, h, put_same]
      · simp [raise, h, h1, put_other h1]

theorem Ready.play : ∀ {L : List Nat} {b : Board}, Ready P K b L →
    Play (Stroke P) (Legal P K) b (run b (lifts L)) (raise b L)
  | [], b, h => by
    have : raise b [] = b := by funext j; simp [raise]
    rw [this]; exact .stop h.legal
  | x :: L, b, h => by
    have := h.next.play
    rw [← after_lifts] at this ⊢
    exact .move h.legal ⟨x,out,h.can,rfl⟩ this

theorem Ready.end (h : Ready P K b L) : Legal P K (raise b L) := h.play.last

theorem outs_raise : ∀ {L : List Nat} {b : Board}, Ready P K b L →
    outs P (raise b L) = outs P b + L.length
  | [], b, _ => by
    have : raise b [] = b := by funext j; simp [raise]
    rw [this]; rfl
  | x :: L, b, h => by
    have hx := h.light x (.head _)
    have := outs_raise h.next
    rw [← after_lifts] at this ⊢
    show outs P (after (put b x out) (lifts L)) = _
    rw [this, outs_lift hx.1 (by rw [hx.2]; decide), List.length_cons]; omega

/-- Lifts can be made in any order. -/
theorem lifts_perm (p : L.Perm L') : ∀ {b : Board}, Ready P K b L → ∀ w,
    Homotopic (Stroke P) (Legal P K) b (run b (lifts L ++ w)) (run b (lifts L' ++ w)) := by
  induction p with
  | nil => intro b _ w; exact .refl _ _
  | cons x _ ih => intro b h w; exact .cons h.next.legal ⟨x,out,h.can,rfl⟩ (ih h.next w)
  | swap x y l =>
    intro b h w
    have hyx : y ≠ x := by
      have := (List.nodup_cons.mp h.nodup).1
      rintro rfl; exact this (.head _)
    have hx : Can P b x out := by
      have := h.light x (.tail _ (.head _))
      exact ⟨this.1,.inr ⟨by rw [this.2]; decide,rfl⟩⟩
    refine exchange hyx h.can hx h.next.legal ?_ h.next.next.legal _
    rcases (h.light x (.tail _ (.head _))) with ⟨h1,h2⟩
    refine ⟨h.agree.lift x,?_⟩
    have := h.room
    rw [outs_lift h1 (by rw [h2]; decide)]
    simp only [List.length_cons] at this; omega
  | trans p _ ih1 ih2 =>
    intro b h w
    exact (ih1 h w).trans (ih2 ⟨h.agree,p.nodup h.nodup,fun u hu => h.light u (p.mem_iff.mpr hu),
      by rw [← p.length_eq]; exact h.room⟩ w)

/-- A dark placement can wait until further plaques are lifted, if there is room for all. -/
theorem place_later : ∀ {L : List Nat} {b : Board}, Ready P K b L → x ∈ P.seats → b x = out →
    (∀ j, j ∈ P.seats → P.adj x j = true → b j ≠ light) → ∀ w,
    Homotopic (Stroke P) (Legal P K) b (run b ((x,dark) :: (lifts L ++ w)))
      (run b (lifts L ++ (x,dark) :: w))
  | [], b, _, _, _, _, w => .refl _ _
  | u :: L, b, h, hx, hb, clear, w => by
    have hu := h.light u (.head _)
    have hxu : x ≠ u := by rintro rfl; rw [hu.2] at hb; exact absurd hb (by decide)
    have cx : Can P b x dark := ⟨hx,.inl ⟨hb,by decide⟩⟩
    have o1 := outs_drop (f := dark) hx hb (by decide)
    have o2 := outs_lift hu.1 (show b u ≠ out by rw [hu.2]; decide)
    have o3 := outs_lift (b := put b x dark) hu.1
      (by rw [put_other hxu.symm, hu.2]; decide)
    have r := h.room
    rw [List.length_cons] at r
    have l1 : Legal P K (put b x dark) := ⟨h.agree.place clear,by omega⟩
    have step1 := exchange (w := lifts L ++ w) hxu cx h.can l1 h.next.legal
      ⟨(h.agree.place clear).lift u,by omega⟩
    have step2 := place_later h.next hx (by rw [put_other hxu]; exact hb)
      (fun j hj e => by
        by_cases h1 : j = u
        · subst h1; rw [put_same]; decide
        · rw [put_other h1]; exact clear j hj e) w
    exact step1.trans (.cons h.next.legal ⟨u,out,h.can,rfl⟩ step2)

end

/-! ## The script of an order -/

section
variable {P : Panel} {K : Nat} {b : Board} {i j x y u : Nat} {L L' : List Nat} {o o' pre : List Nat}

/-- `u` is the seat `x` or a neighbor of it. -/
def near (P : Panel) (x u : Nat) : Bool := u == x || P.adj x u

/-- The plaques that still have to be lifted before the plaque of `x` can take its dark face. -/
def need (P : Panel) (b : Board) (x : Nat) : List Nat :=
  P.seats.filter fun u => near P x u && b u == light

/-- Lift what has to be lifted, then place the plaque of `x` dark. -/
def one (P : Panel) (b : Board) (x : Nat) : Script := lifts (need P b x) ++ [(x,dark)]

/-- The script that places the plaques dark in a given order and lifts each plaque only when it has
to. -/
def script (P : Panel) : Board → List Nat → Script
  | _, [] => []
  | b, x :: o => one P b x ++ script P (after b (one P b x)) o

/-- All plaques lie with the light face up. -/
def start : Board := fun _ => light

/-- The arrangement after the plaques of `pre` were placed: the other ones next to them are out. -/
def state (P : Panel) (pre : List Nat) : Board := fun u =>
  if u ∈ pre then dark else if u ∈ P.seats ∧ pre.any (fun x => near P x u) = true then out else light

/-- The number of plaques that are out at the same time when the seats `V` are next, after the
seats `pre`. -/
def load (P : Panel) (pre V : List Nat) : Nat :=
  P.seats.countP fun u => !pre.contains u && (pre ++ V).any fun x => near P x u

theorem near_self (P : Panel) (x : Nat) : near P x x = true := by simp [near]
theorem near_symm (P : Panel) (x u : Nat) : near P x u = near P u x := by
  rw [near, near, P.symm x u, show (u == x) = (x == u) by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Eq.symm,Eq.symm⟩]

theorem state_start (P : Panel) : state P [] = start := by funext u; simp [state, start]

theorem state_dark : state P pre u = dark ↔ u ∈ pre := by
  unfold state; split
  · simp [*]
  · rename_i h; split <;> simp [h]
theorem state_out : state P pre u = out ↔ u ∉ pre ∧ u ∈ P.seats ∧ ∃ x, x ∈ pre ∧ near P x u = true := by
  unfold state; split
  · simp [*]
  · rename_i h
    simp only [List.any_eq_true]
    split
    · rename_i h1; simp [h, h1]
    · rename_i h1
      constructor
      · intro h2; exact absurd h2 (by decide)
      · rintro ⟨_,h2⟩; exact absurd h2 h1
theorem state_light : state P pre u = light ↔ u ∉ pre ∧ (u ∈ P.seats → ∀ x, x ∈ pre → near P x u = false) := by
  unfold state; split
  · simp [*]
  · split <;> simp_all

/-- The arrangement depends only on the set of seats that are dark. -/
theorem state_congr {pre' : List Nat} (h : ∀ u, u ∈ pre ↔ u ∈ pre') : state P pre = state P pre' := by
  funext u
  unfold state
  have h1 : pre.any (fun x => near P x u) = pre'.any (fun x => near P x u) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨x,a,b⟩ => ⟨x,(h x).mp a,b⟩,fun ⟨x,a,b⟩ => ⟨x,(h x).mpr a,b⟩⟩
  rw [h1]
  by_cases h2 : u ∈ pre
  · rw [if_pos h2, if_pos ((h u).mp h2)]
  · rw [if_neg h2, if_neg (fun h3 => h2 ((h u).mpr h3))]

theorem state_agree (P : Panel) (pre : List Nat) : Agree P (state P pre) := by
  intro i hi j _ e h1 h2
  rw [state_light] at h1
  rw [state_dark] at h2
  have := h1.2 hi j h2
  rw [near, P.symm j i, e] at this; simp at this

theorem mem_need : u ∈ need P b x ↔ u ∈ P.seats ∧ near P x u = true ∧ b u = light := by
  simp [need]

theorem load_mono {V V' : List Nat} (h : ∀ x, x ∈ V → x ∈ V' ∨ x ∈ pre) :
    load P pre V ≤ load P pre V' := by
  apply List.countP_mono_left
  intro u _
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_append]
  rintro ⟨h1,x,h2,h3⟩
  refine ⟨h1,x,?_,h3⟩
  rcases h2 with h2 | h2
  · exact .inl h2
  · exact (h x h2).symm

theorem any_false {A : Type} {l : List A} {p : A → Bool} (h : l.any p = false) {x : A} (hx : x ∈ l) :
    p x = false := by
  cases e : p x with
  | false => rfl
  | true => rw [List.any_eq_true.mpr ⟨x,hx,e⟩] at h; exact absurd h (by decide)

theorem countP_add {p q r : Nat → Bool} : ∀ S : List Nat,
    (∀ u, u ∈ S → r u = (p u || q u) ∧ (p u = true → q u = false)) →
    S.countP p + S.countP q = S.countP r
  | [], _ => rfl
  | s :: S, h => by
    have := countP_add S fun u hu => h u (.tail _ hu)
    obtain ⟨h1,h2⟩ := h s (.head _)
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ← this, h1]
    revert h2
    cases p s <;> cases q s <;> simp <;> omega

/-- The plaques that are out, together with the ones that still have to be lifted for the seats
`V`. -/
theorem load_split (P : Panel) (pre V : List Nat) : outs P (state P pre) +
    (P.seats.countP fun u => V.any (fun x => near P x u) && state P pre u == light) =
    load P pre V := by
  apply countP_add
  intro u hu
  rw [List.any_append]
  by_cases h : u ∈ pre
  · have h2 : pre.contains u = true := by simpa using h
    rw [state_dark.mpr h, h2]; simp
  · have h2 : pre.contains u = false := by simpa using h
    rw [h2]
    cases e : pre.any fun x => near P x u with
    | true =>
      rw [state_out.mpr ⟨h,hu,List.any_eq_true.mp e⟩]; simp
    | false =>
      have : state P pre u = light := by
        rw [state_light]
        exact ⟨h,fun _ x hx => any_false e hx⟩
      rw [this]; simp

theorem outs_le_load (P : Panel) (pre V : List Nat) : outs P (state P pre) ≤ load P pre V := by
  rw [← load_split]; omega

/-! ### One placement -/

theorem need_length (P : Panel) (pre : List Nat) (x : Nat) :
    outs P (state P pre) + (need P (state P pre) x).length = load P pre [x] := by
  rw [← load_split, need, ← List.countP_eq_length_filter]
  simp

theorem need_ready (h : load P pre [x] ≤ K) : Ready P K (state P pre) (need P (state P pre) x) where
  agree := state_agree P pre
  nodup := P.nodup.sublist (List.filter_sublist _)
  light u hu := by rw [mem_need] at hu; exact ⟨hu.1,hu.2.2⟩
  room := by rw [need_length]; exact h

theorem raise_need (hx : x ∈ P.seats) (hp : x ∉ pre) : raise (state P pre) (need P (state P pre) x) x = out := by
  unfold raise
  split
  · rfl
  · rename_i h
    rw [mem_need] at h
    cases e : state P pre x with
    | light => exact absurd ⟨hx,near_self P x,e⟩ h
    | out => rfl
    | dark => exact absurd (state_dark.mp e) hp

theorem raise_clear {b : Board} (L : List Nat) (hL : ∀ u, u ∈ need P b x → u ∈ L) :
    ∀ j, j ∈ P.seats → P.adj x j = true → raise b L j ≠ light := by
  intro j hj e h
  unfold raise at h
  split at h
  · exact absurd h (by decide)
  · rename_i h1
    exact h1 (hL j (mem_need.mpr ⟨hj,by simp [near, e],h⟩))

/-- After the lifts and the placement the arrangement is again the one that belongs to the seats
that are dark. -/
theorem after_one (hx : x ∈ P.seats) (hp : x ∉ pre) :
    after (state P pre) (one P (state P pre) x) = state P (pre ++ [x]) := by
  rw [one, after_append, after_lifts]
  show put (raise _ _) x dark = _
  funext u
  by_cases h : u = x
  · subst h; rw [put_same]; symm; rw [state_dark]; simp
  rw [put_other h]
  unfold raise
  by_cases h1 : u ∈ need P (state P pre) x
  · rw [if_pos h1]
    obtain ⟨h2,h3,h4⟩ := mem_need.mp h1
    rw [state_light] at h4
    symm; rw [state_out]
    exact ⟨by simp [h4.1, h],h2,x,by simp,h3⟩
  · rw [if_neg h1]
    cases e : state P pre u with
    | dark => symm; rw [state_dark] at e ⊢; simp [e]
    | out =>
      rw [state_out] at e
      obtain ⟨h2,h3,v,h4,h5⟩ := e
      symm; rw [state_out]
      exact ⟨by simp [h2, h],h3,v,by simp [h4],h5⟩
    | light =>
      have h5 := e
      rw [state_light] at e
      symm; rw [state_light]
      refine ⟨by simp [e.1, h],fun h2 v hv => ?_⟩
      rcases List.mem_append.mp hv with h3 | h3
      · exact e.2 h2 v h3
      · have : v = x := by simpa using h3
        subst this
        cases e' : near P v u with
        | false => rfl
        | true => exact absurd (mem_need.mpr ⟨h2,e',h5⟩) h1

/-- One placement is legal if its load fits. -/
theorem one_play (hx : x ∈ P.seats) (hp : x ∉ pre) (h : load P pre [x] ≤ K) :
    Play (Stroke P) (Legal P K) (state P pre) (run (state P pre) (one P (state P pre) x))
      (state P (pre ++ [x])) := by
  have r := need_ready h
  have last := r.end
  have o := raise_need hx hp
  have place : Can P (raise (state P pre) (need P (state P pre) x)) x dark := ⟨hx,.inl ⟨o,by decide⟩⟩
  have l : Legal P K (put (raise (state P pre) (need P (state P pre) x)) x dark) :=
    ⟨last.1.place (raise_clear _ fun _ h => h),by
      have := outs_drop (f := dark) hx o (by decide); have := last.2; omega⟩
  have e := after_one (P := P) hx hp
  rw [one, after_append, after_lifts] at e
  rw [one, run_append, after_lifts, ← e]
  exact r.play.append (.move last ⟨x,dark,place,rfl⟩ (.stop l))

/-! ### Two placements in the other order -/

/-- Two orders of the remaining seats after `pre` whose scripts deform into each other. -/
def Same (P : Panel) (K : Nat) (pre o o' : List Nat) : Prop :=
  Homotopic (Stroke P) (Legal P K) (state P pre) (run (state P pre) (script P (state P pre) o))
    (run (state P pre) (script P (state P pre) o'))

theorem Same.cons (hx : x ∈ P.seats) (hp : x ∉ pre) (h : load P pre [x] ≤ K)
    (s : Same P K (pre ++ [x]) o o') : Same P K pre (x :: o) (x :: o') := by
  unfold Same at *
  rw [script, script, run_append, run_append, after_one hx hp]
  exact s.left (one_play hx hp h)

theorem filter_perm {p q r : Nat → Bool} : ∀ S : List Nat,
    (∀ u, u ∈ S → r u = (p u || q u) ∧ (p u = true → q u = false)) →
    (S.filter p ++ S.filter q).Perm (S.filter r)
  | [], _ => .nil
  | s :: S, h => by
    have ih := filter_perm S fun u hu => h u (.tail _ hu)
    obtain ⟨h1,h2⟩ := h s (.head _)
    cases e : p s with
    | true =>
      have e' := h2 e
      rw [List.filter_cons_of_pos e, List.filter_cons_of_neg (by simp [e']),
        List.filter_cons_of_pos (by rw [h1, e]; rfl)]
      exact ih.cons s
    | false =>
      cases e' : q s with
      | true =>
        rw [List.filter_cons_of_neg (by simp [e]), List.filter_cons_of_pos e',
          List.filter_cons_of_pos (by rw [h1, e, e']; rfl)]
        exact List.perm_middle.trans (ih.cons s)
      | false =>
        rw [List.filter_cons_of_neg (by simp [e]), List.filter_cons_of_neg (by simp [e']),
          List.filter_cons_of_neg (by rw [h1, e, e']; decide)]
        exact ih

/-- A plaque that is still seated after `x` was placed was seated before and is no neighbor. -/
theorem light_next (hu : u ∈ P.seats) :
    state P (pre ++ [x]) u = light ↔ state P pre u = light ∧ near P x u = false := by
  rw [state_light, state_light]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨fun h => h1 (by simp [h]),fun hu v hv => h2 hu v (by simp [hv])⟩,h2 hu x (by simp)⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨fun h => ?_,fun _ v hv => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact h1 h
      · have : u = x := by simpa using h
        subst this; rw [near_self] at h3; exact absurd h3 (by decide)
    · rcases List.mem_append.mp hv with h | h
      · exact h2 hu v h
      · have : v = x := by simpa using h
        subst this; exact h3

/-- The plaques that `x` needs and those that `y` needs afterwards. -/
def both (P : Panel) (pre : List Nat) (x y : Nat) : List Nat :=
  need P (state P pre) x ++ need P (state P (pre ++ [x])) y

theorem both_perm (P : Panel) (pre : List Nat) (x y : Nat) : (both P pre x y).Perm
    (P.seats.filter fun u => (near P x u || near P y u) && state P pre u == light) := by
  apply filter_perm
  intro u hu
  have h := light_next (P := P) (pre := pre) (x := x) hu
  have h' : (state P (pre ++ [x]) u == light) = (state P pre u == light && !near P x u) := by
    rw [Bool.eq_iff_iff]; simpa using h
  rw [h']
  cases near P x u <;> cases near P y u <;> cases state P pre u == light <;> decide

theorem both_ready (h : load P pre [x,y] ≤ K) : Ready P K (state P pre) (both P pre x y) where
  agree := state_agree P pre
  nodup := (both_perm P pre x y).symm.nodup (P.nodup.sublist (List.filter_sublist _))
  light u hu := by
    have := (both_perm P pre x y).mem_iff.mp hu
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1,this.2.2⟩
  room := by
    rw [(both_perm P pre x y).length_eq, ← List.countP_eq_length_filter]
    have := load_split P pre [x,y]
    simp only [List.any_cons, List.any_nil, Bool.or_false] at this
    rw [this]; exact h

theorem lifts_append (L L' : List Nat) : lifts (L ++ L') = lifts L ++ lifts L' := List.map_append _ _ _

theorem raise_raise (b : Board) (L L' : List Nat) : raise (raise b L) L' = raise b (L ++ L') := by
  rw [← after_lifts, ← after_lifts, ← after_lifts, lifts_append, after_append]

theorem ready_split : ∀ {L : List Nat} {b : Board}, Ready P K b (L ++ L') →
    Ready P K b L ∧ Ready P K (raise b L) L'
  | [], b, h => by
    have : raise b [] = b := by funext j; simp [raise]
    rw [this]
    exact ⟨⟨h.agree,.nil,fun _ h => absurd h (by simp),by have := h.room; simp at this ⊢; omega⟩,h⟩
  | x :: L, b, h => by
    obtain ⟨_,h2⟩ := ready_split (L := L) (Ready.next (x := x) h)
    rw [← after_lifts] at h2 ⊢
    refine ⟨⟨h.agree,?_,fun u hu => h.light u (by simp at hu ⊢; rcases hu with h | h <;> simp [h]),?_⟩,h2⟩
    · exact h.nodup.sublist (List.sublist_append_left (x :: L) L')
    · have := h.room; simp at this ⊢; omega

/-- First all lifts for `x` and `y`, then both placements. -/
theorem lift_both (hx : x ∈ P.seats) (hy : y ∈ P.seats) (hpx : x ∉ pre) (hpy : y ∉ pre)
    (hxy : x ≠ y) (h : load P pre [x,y] ≤ K) (o : List Nat) :
    Homotopic (Stroke P) (Legal P K) (state P pre) (run (state P pre) (script P (state P pre) (x :: y :: o)))
      (run (state P pre) (lifts (both P pre x y) ++
        (x,dark) :: (y,dark) :: script P (state P (pre ++ [x,y])) o)) := by
  have r := both_ready h
  obtain ⟨r1,r2⟩ := ready_split r
  have e1 := after_one (P := P) hx hpx
  have hpy' : y ∉ pre ++ [x] := by simp [hpy, hxy.symm]
  have e2 := after_one (P := P) hy hpy'
  rw [show pre ++ [x] ++ [y] = pre ++ [x,y] by simp] at e2
  rw [script, script, e1, e2, one, one]
  have s := place_later r2 hx (raise_need hx hpx) (raise_clear _ fun _ h => h)
    ((y,dark) :: script P (state P (pre ++ [x,y])) o)
  have t := s.left r1.play
  rw [both, lifts_append]
  rw [← after_lifts, ← run_append, ← run_append] at t
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using t

/-- **Exchange of two placements.** If everything can be lifted that both seats need, the two
placements can be exchanged. -/
theorem Same.swap (hx : x ∈ P.seats) (hy : y ∈ P.seats) (hpx : x ∉ pre) (hpy : y ∉ pre)
    (hxy : x ≠ y) (h : load P pre [x,y] ≤ K) (o : List Nat) :
    Same P K pre (x :: y :: o) (y :: x :: o) := by
  have h' : load P pre [y,x] ≤ K := Nat.le_trans (load_mono (by simp)) h
  have a := lift_both hx hy hpx hpy hxy h o
  have b := lift_both hy hx hpy hpx hxy.symm h' o
  have e : state P (pre ++ [y,x]) = state P (pre ++ [x,y]) :=
    state_congr fun u => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [or_comm (a := u = y)]
  rw [e] at b
  have r := both_ready h
  have p : (both P pre x y).Perm (both P pre y x) := by
    refine (both_perm P pre x y).trans (.trans (.of_eq ?_) (both_perm P pre y x).symm)
    congr 1; funext u; rw [Bool.or_comm]
  -- the exchange itself, with everything lifted
  have out_of : ∀ z, z ∈ P.seats → z ∉ pre → (∀ u, u ∈ P.seats → near P z u = true →
      state P pre u = light → u ∈ both P pre x y) →
      raise (state P pre) (both P pre x y) z = out ∧
      ∀ j, j ∈ P.seats → P.adj z j = true → raise (state P pre) (both P pre x y) j ≠ light := by
    intro z hz hpz all
    constructor
    · unfold raise; split
      · rfl
      · rename_i h1
        cases e : state P pre z with
        | light => exact absurd (all z hz (near_self P z) e) h1
        | out => rfl
        | dark => exact absurd (state_dark.mp e) hpz
    · exact raise_clear _ fun u hu => by
        obtain ⟨h1,h2,h3⟩ := mem_need.mp hu
        exact all u h1 h2 h3
  have mem : ∀ u, u ∈ P.seats → (near P x u = true ∨ near P y u = true) → state P pre u = light →
      u ∈ both P pre x y := by
    intro u h1 h2 h3
    refine (both_perm P pre x y).mem_iff.mpr (List.mem_filter.mpr ⟨h1,?_⟩)
    simpa [h3] using h2
  obtain ⟨ox,cx⟩ := out_of x hx hpx fun u h1 h2 h3 => mem u h1 (.inl h2) h3
  obtain ⟨oy,cy⟩ := out_of y hy hpy fun u h1 h2 h3 => mem u h1 (.inr h2) h3
  have l := r.end
  have n1 := outs_drop (f := dark) hx ox (by decide)
  have n2 := outs_drop (f := dark) hy oy (by decide)
  have n3 := outs_drop (b := put (raise (state P pre) (both P pre x y)) x dark) (f := dark) hy
    (by rw [put_other hxy.symm]; exact oy) (by decide)
  have l2 := l.2
  have m := exchange (K := K) hxy ⟨hx,.inl ⟨ox,by decide⟩⟩ ⟨hy,.inl ⟨oy,by decide⟩⟩
    ⟨l.1.place cx,by omega⟩ ⟨l.1.place cy,by omega⟩
    ⟨(l.1.place cx).place (fun j hj e => by
      by_cases h1 : j = x
      · subst h1; rw [put_same]; decide
      · rw [put_other h1]; exact cy j hj e),by omega⟩ (script P (state P (pre ++ [x,y])) o)
  have m := m.left r.play
  rw [← after_lifts, ← run_append, ← run_append] at m
  exact (a.trans m).trans ((lifts_perm p r _).trans b.symm)

end

/-! ## Rectangular panels and their two sweeps -/

/-- The panel with `n` columns of `m` seats. Seats are numbered from 0 down each column, one column
after the other. -/
def grid (m n : Nat) : Panel where
  seats := List.range (m*n)
  adj i j := (i / m == j / m && (i + 1 == j || j + 1 == i)) || (i + m == j || j + m == i)
  nodup := List.nodup_range _
  symm i j := by
    have h1 : (i / m == j / m) = (j / m == i / m) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Eq.symm,Eq.symm⟩
    dsimp only
    rw [h1, Bool.or_comm (i + 1 == j), Bool.or_comm (i + m == j)]

/-- All plaques of the panel lie with the dark face up. -/
def finish (P : Panel) : Board := fun u => if u ∈ P.seats then dark else light

/-- The sweep through the seats in ascending order, and the one in descending order, as lists of
arrangements. Each plaque is lifted only when it has to be. -/
def sweep (P : Panel) : List Board := run start (script P start P.seats)
def sweepBack (P : Panel) : List Board := run start (script P start P.seats.reverse)

section
variable {m n K a r x y u : Nat} {pre o : List Nat}

theorem near_grid (hm : 0 < m) (h : near (grid m n) x u = true) : u ≤ x + m ∧ x ≤ u + m := by
  simp only [near, grid, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem mem_grid : u ∈ (grid m n).seats ↔ u < m * n := List.mem_range

/-- An interval of `c` numbers holds at most `c` seats. -/
theorem count_window (lo c : Nat) : ∀ N, (List.range N).countP (fun u => decide (lo ≤ u ∧ u < lo + c)) ≤
    min c (N - lo)
  | 0 => by simp
  | N+1 => by
    have := count_window lo c N
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases h : lo ≤ N ∧ N < lo + c
    · rw [if_pos (decide_eq_true h)]; omega
    · rw [if_neg (by rw [decide_eq_true_eq]; exact h)]; omega

theorem countP_or (p q : Nat → Bool) : ∀ S : List Nat,
    S.countP (fun u => p u || q u) ≤ S.countP p + S.countP q
  | [] => Nat.le_refl _
  | s :: S => by
    have := countP_or p q S
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases p s <;> cases q s <;> simp <;> omega

/-- The seats of `pre` are all seats outside the interval of `r` seats that starts at `a`. -/
def Outside (m n a r : Nat) (pre : List Nat) : Prop :=
  ∀ u, u ∈ pre ↔ u < m * n ∧ (u < a ∨ a + r ≤ u)

theorem Outside.left (h : Outside m n a (r+1) pre) (hr : a + (r+1) ≤ m * n) :
    Outside m n (a+1) r (pre ++ [a]) := by
  intro u; rw [List.mem_append, h u, List.mem_singleton]; omega
theorem Outside.right (h : Outside m n a (r+1) pre) (hr : a + (r+1) ≤ m * n) :
    Outside m n a r (pre ++ [a+r]) := by
  intro u; rw [List.mem_append, h u, List.mem_singleton]; omega

/-- With both ends of the interval next, at most `m+1` plaques at each end are out. -/
theorem load_ends (hm : 0 < m) (h : Outside m n a (r+1) pre) :
    load (grid m n) pre [a,a+r] ≤ 2 * m + 2 := by
  have h1 := count_window a (m+1) (m*n)
  have h2 := count_window (a+r-m) (m+1) (m*n)
  have h3 := countP_or (fun u => decide (a ≤ u ∧ u < a + (m+1)))
    (fun u => decide (a+r-m ≤ u ∧ u < a+r-m + (m+1))) (List.range (m*n))
  refine Nat.le_trans (List.countP_mono_left fun u hu => ?_) (Nat.le_trans h3 (by omega))
  have hu := List.mem_range.mp hu
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h4,x,h5,h6⟩
  have h7 : ¬ u ∈ pre := by simpa using h4
  rw [h u] at h7
  rw [h x] at h5
  have := near_grid hm h6
  omega

theorem load_first (hm : 0 < m) (h : Outside m n a (r+1) pre) :
    load (grid m n) pre [a] ≤ 2 * m + 2 :=
  Nat.le_trans (load_mono (by simp)) (load_ends hm h)
theorem load_last (hm : 0 < m) (h : Outside m n a (r+1) pre) :
    load (grid m n) pre [a+r] ≤ 2 * m + 2 :=
  Nat.le_trans (load_mono (by simp)) (load_ends hm h)

/-- In a plain sweep at most `m+1` plaques are out. -/
theorem load_up (hm : 0 < m) (h : Outside m n a (r+1) pre) (hr : a + (r+1) = m * n) :
    load (grid m n) pre [a] ≤ m + 1 := by
  have h1 := count_window a (m+1) (m*n)
  refine Nat.le_trans (List.countP_mono_left fun u hu => ?_) (Nat.le_trans h1 (by omega))
  have hu := List.mem_range.mp hu
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_append,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h4,x,h5,h6⟩
  have h7 : ¬ u ∈ pre := by simpa using h4
  rw [h u] at h7
  rw [h x] at h5
  have := near_grid hm h6
  omega
theorem load_down (hm : 0 < m) (h : Outside m n 0 (r+1) pre) :
    load (grid m n) pre [0+r] ≤ m + 1 := by
  have h1 := count_window (r-m) (m+1) (m*n)
  refine Nat.le_trans (List.countP_mono_left fun u hu => ?_) (Nat.le_trans h1 (by omega))
  have hu := List.mem_range.mp hu
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_append,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h4,x,h5,h6⟩
  have h7 : ¬ u ∈ pre := by simpa using h4
  rw [h u] at h7
  rw [h x] at h5
  have := near_grid hm h6
  omega

theorem reverse_next (a r : Nat) :
    (List.range' a (r+1)).reverse = (a+r) :: (List.range' a r).reverse := by
  rw [List.range'_concat, List.reverse_append]; simp

/-- **Turning an interval around.** The seats that are left form an interval. With `2m+2` free seats
the script that goes up through it deforms into the script that goes down. -/
theorem turn (hm : 0 < m) (hK : 2 * m + 2 ≤ K) : ∀ r a pre, a + r ≤ m * n → Outside m n a r pre →
    Same (grid m n) K pre (List.range' a r) (List.range' a r).reverse := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro a pre hr h
    match r, ih, hr, h with
    | 0, _, _, _ => exact .refl _ _
    | 1, _, _, _ => exact .refl _ _
    | r+2, ih, hr, h =>
      have ina : a ∈ (grid m n).seats := mem_grid.mpr (by omega)
      have iny : a+(r+1) ∈ (grid m n).seats := mem_grid.mpr (by omega)
      have npa : a ∉ pre := by rw [h]; omega
      have npy : a+(r+1) ∉ pre := by rw [h]; omega
      have le1 := Nat.le_trans (load_first hm h) hK
      have le2 := Nat.le_trans (load_last hm h) hK
      have le3 := Nat.le_trans (load_ends hm h) hK
      have hl := h.left hr
      have hR := h.right hr
      -- first the seat at the lower end, then the others downward
      have s1 : Same (grid m n) K pre (List.range' a (r+2)) (a :: (List.range' (a+1) (r+1)).reverse) :=
        Same.cons ina npa le1 (ih (r+1) (by omega) (a+1) _ (by omega) hl)
      rw [reverse_next, show a + 1 + r = a + (r+1) by omega] at s1
      -- exchange the two ends
      have s2 := Same.swap ina iny npa npy (by omega) le3 (List.range' (a+1) r).reverse
      -- turn the others around twice
      have s3 : Same (grid m n) K (pre ++ [a+(r+1)]) (a :: (List.range' (a+1) r).reverse)
          (List.range' a (r+1)) := by
        refine Same.cons ina (by simp [npa]) (Nat.le_trans (load_first hm hR) hK) ?_
        exact (ih r (by omega) (a+1) _ (by omega) (hR.left (by omega))).symm
      have s4 := ih (r+1) (by omega) a _ (by omega) hR
      have s5 := Same.cons iny npy le2 (s3.trans s4)
      rw [← reverse_next] at s5
      exact (s1.trans s2).trans s5

theorem state_all {P : Panel} (h : ∀ u, u ∈ pre ↔ u ∈ P.seats) : state P pre = finish P := by
  funext u
  unfold finish
  split
  · rename_i h1; rw [state_dark, h]; exact h1
  · rename_i h1
    rw [state_light]; exact ⟨fun h2 => h1 ((h u).mp h2),fun h2 => absurd h2 h1⟩

theorem up_play (hm : 0 < m) (hK : m + 1 ≤ K) : ∀ r a pre, a + r = m * n → Outside m n a r pre →
    Play (Stroke (grid m n)) (Legal (grid m n) K) (state (grid m n) pre)
      (run (state (grid m n) pre) (script (grid m n) (state (grid m n) pre) (List.range' a r)))
      (finish (grid m n))
  | 0, a, pre, hr, h => by
    have e : state (grid m n) pre = finish (grid m n) :=
      state_all fun u => by rw [h, mem_grid]; omega
    rw [← e]
    refine .stop ⟨state_agree _ _,?_⟩
    have : outs (grid m n) (finish (grid m n)) = 0 := by
      apply (List.countP_eq_zero _).mpr
      intro u hu; simp [finish, hu]
    rw [e, this]; omega
  | r+1, a, pre, hr, h => by
    have ina : a ∈ (grid m n).seats := mem_grid.mpr (by omega)
    have npa : a ∉ pre := by rw [h]; omega
    have one := one_play (K := K) ina npa (Nat.le_trans (load_up hm h hr) hK)
    have rest := up_play hm hK r (a+1) _ (by omega) (h.left (by omega))
    show Play _ _ _ (run _ (script _ _ (a :: List.range' (a+1) r))) _
    rw [script, run_append, after_one ina npa]
    exact one.append rest

theorem down_play (hm : 0 < m) (hK : m + 1 ≤ K) : ∀ r pre, r ≤ m * n → Outside m n 0 r pre →
    Play (Stroke (grid m n)) (Legal (grid m n) K) (state (grid m n) pre)
      (run (state (grid m n) pre) (script (grid m n) (state (grid m n) pre) (List.range' 0 r).reverse))
      (finish (grid m n))
  | 0, pre, _, h => by
    have e : state (grid m n) pre = finish (grid m n) :=
      state_all fun u => by rw [h, mem_grid]; omega
    rw [← e]
    refine .stop ⟨state_agree _ _,?_⟩
    have : outs (grid m n) (finish (grid m n)) = 0 := by
      apply (List.countP_eq_zero _).mpr
      intro u hu; simp [finish, hu]
    rw [e, this]; omega
  | r+1, pre, _, h => by
    have ina : 0+r ∈ (grid m n).seats := mem_grid.mpr (by omega)
    have npa : 0+r ∉ pre := by rw [h]; omega
    have one := one_play (K := K) ina npa (Nat.le_trans (load_down hm h) hK)
    have rest := down_play hm hK r _ (by omega) (h.right (by omega))
    rw [reverse_next, script, run_append, after_one ina npa]
    exact one.append rest

theorem outside_none (m n : Nat) : Outside m n 0 (m*n) [] := by
  intro u; simp

/-- **Both sweeps need only `m+1` free seats**, on every panel with `m` rows. -/
theorem sweeps_legal (hm : 0 < m) (n : Nat) :
    Play (Stroke (grid m n)) (Legal (grid m n) (m+1)) start (sweep (grid m n)) (finish (grid m n)) ∧
    Play (Stroke (grid m n)) (Legal (grid m n) (m+1)) start (sweepBack (grid m n))
      (finish (grid m n)) := by
  have a := up_play hm (Nat.le_refl (m+1)) (m*n) 0 [] (by omega) (outside_none m n)
  have b := down_play hm (Nat.le_refl (m+1)) (m*n) [] (by omega) (outside_none m n)
  rw [state_start, ← List.range_eq_range'] at a b
  exact ⟨a,b⟩

/-- **With `2m+2` free seats the two sweeps can be exchanged**, on every panel with `m` rows. -/
theorem sweeps_exchange (hm : 0 < m) (n : Nat) :
    Homotopic (Stroke (grid m n)) (Legal (grid m n) (2*m+2)) start (sweep (grid m n))
      (sweepBack (grid m n)) := by
  have a := turn (K := 2*m+2) hm (Nat.le_refl _) (m*n) 0 [] (by omega) (outside_none m n)
  unfold Same at a
  rw [state_start, ← List.range_eq_range'] at a
  exact a

end

/-! ## The score of a play

Call some seats the left part. Whenever the board goes from no dark plaque to one, add 1 if this
plaque is in the left part. On the way back from one to none subtract it again. -/

/-- No plaque lies with the dark face up. -/
def noDark (P : Panel) (b : Board) : Bool := P.seats.all fun i => b i != dark

/-- 1 if a plaque of the left part lies with the dark face up, otherwise 0. -/
def worth (P : Panel) (left : Nat → Bool) (b : Board) : Int :=
  if (P.seats.any fun i => left i && b i == dark) = true then 1 else 0

/-- What one stroke adds to the score. -/
def jump (P : Panel) (left : Nat → Bool) (a b : Board) : Int :=
  if noDark P a then (if noDark P b then 0 else worth P left b)
  else if noDark P b then - worth P left a else 0

/-- The score of a play that starts at `a`. -/
def score (P : Panel) (left : Nat → Bool) : Board → List Board → Int
  | _, [] => 0
  | a, b :: α => jump P left a b + score P left b α

section
variable {P : Panel} {K : Nat} {left : Nat → Bool} {a b c d e f : Board} {x y u : Nat}

/-- `x` is the only seat whose plaque lies with the dark face up. -/
def Single (P : Panel) (b : Board) (x : Nat) : Prop :=
  x ∈ P.seats ∧ b x = dark ∧ ∀ u, u ∈ P.seats → b u = dark → u = x

theorem noDark_iff : noDark P b = true ↔ ∀ u, u ∈ P.seats → b u ≠ dark := by
  simp [noDark]

theorem Stroke.symm (h : Stroke P a b) : Stroke P b a := by
  obtain ⟨i,f,⟨h1,h2⟩,rfl⟩ := h
  refine ⟨i,a i,⟨h1,?_⟩,?_⟩
  · rw [put_same]
    rcases h2 with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · exact .inr ⟨h4,h3⟩
    · exact .inl ⟨h4,h3⟩
  · funext j
    by_cases h : j = i
    · rw [h, put_same]
    · rw [put_other h, put_other h]

/-- A square of four different arrangements is an exchange of two strokes on different seats. -/
theorem square_is_exchange (cd : Stroke P c d) (de : Stroke P d e) (cf : Stroke P c f)
    (fe : Stroke P f e) (hce : c ≠ e) (hdf : d ≠ f) :
    ∃ i j g h, i ≠ j ∧ Can P c i g ∧ Can P c j h ∧ d = put c i g ∧ f = put c j h ∧
      e = put (put c i g) j h := by
  obtain ⟨i,g,ci,rfl⟩ := cd
  obtain ⟨j,h,cj,rfl⟩ := de
  obtain ⟨k,g',ck,rfl⟩ := cf
  obtain ⟨l,h',_,he⟩ := fe
  -- a stroke changes the plaque of its seat
  have move : ∀ {b : Board} {i f}, Can P b i f → f ≠ b i := by
    rintro b i f ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ h3
    · exact h2 (h3.trans h1)
    · exact h1 (h3.symm.trans h2)
  have at' : ∀ u, put (put c i g) j h u = put (put c k g') l h' u := fun u => congrFun he u
  by_cases hij : i = j
  · -- both strokes of the first way on one seat: then the second way is the same
    exfalso
    subst hij
    have e1 : ∀ u, u ≠ i → put (put c i g) i h u = c u := fun u hu => by
      rw [put_other hu, put_other hu]
    have e2 : h ≠ c i := by
      intro h1
      apply hce
      funext u
      by_cases hu : u = i
      · rw [hu, put_same]; exact h1.symm
      · rw [e1 u hu]
    by_cases hki : k = i
    · subst hki
      apply hdf
      have a : g = g' := by
        have m1 := move cj
        rw [put_same] at m1
        rcases ci with ⟨_,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
        · rcases cj with ⟨_,⟨h3,_⟩ | ⟨_,h4⟩⟩
          · rw [put_same] at h3; exact absurd h3 h2
          · exact absurd (h4.trans h1.symm) e2
        · rcases ck with ⟨_,⟨h3,_⟩ | ⟨_,h4⟩⟩
          · exact absurd h3 h1
          · rw [h2, h4]
      rw [a]
    · have h1 := at' k
      rw [e1 k hki] at h1
      have hlk : l = k := by
        apply Classical.byContradiction
        intro h2
        rw [put_other (fun h3 => h2 h3.symm), put_same] at h1
        exact move ck h1.symm
      have h3 := at' i
      rw [put_same, hlk, put_other (fun h3 => hki h3.symm), put_other (fun h3 => hki h3.symm)] at h3
      exact e2 h3
  · have ci' := move ci
    have cj' := move cj
    rw [put_other (fun h1 => hij h1.symm)] at cj'
    have ei := at' i
    have ej := at' j
    rw [put_other hij, put_same] at ei
    rw [put_same] at ej
    have hk : k = j := by
      apply Classical.byContradiction
      intro hkj
      have hlj : l = j := by
        apply Classical.byContradiction
        intro h2
        rw [put_other (fun h3 => h2 h3.symm), put_other (fun h3 => hkj h3.symm)] at ej
        exact cj' ej
      subst hlj
      have hki : k = i := by
        apply Classical.byContradiction
        intro h2
        rw [put_other hij, put_other (fun h3 => h2 h3.symm)] at ei
        exact ci' ei
      subst hki
      rw [put_other hij, put_same] at ei
      exact hdf (by rw [ei])
    subst hk
    have hl : l = i := by
      apply Classical.byContradiction
      intro h2
      rw [put_other (fun h3 => h2 h3.symm), put_other hij] at ei
      exact ci' ei
    subst hl
    rw [put_other (fun h1 => hij h1.symm), put_same] at ej
    exact ⟨l,k,g,h,hij,ci,by rw [ej]; exact ck,rfl,by rw [ej],rfl⟩

/-- The stroke that makes the first dark plaque places it, and all neighbors are out then. -/
theorem first_dark (h : Stroke P a b) (ha : noDark P a = true) (hb : noDark P b = false)
    (agree : Agree P b) : ∃ x, Single P b x ∧ ∀ u, u ∈ P.seats → near P x u = true → a u = out := by
  rw [noDark_iff] at ha
  obtain ⟨i,f,⟨h1,h2⟩,rfl⟩ := h
  have only : ∀ u, u ∈ P.seats → put a i f u = dark → u = i := by
    intro u hu h3
    apply Classical.byContradiction
    intro h4; rw [put_other h4] at h3; exact ha u hu h3
  have hf : f = dark := by
    apply Classical.byContradiction
    intro h3
    have : noDark P (put a i f) = true := noDark_iff.mpr fun u hu h4 => by
      have := only u hu h4
      subst this; rw [put_same] at h4; exact h3 h4
    rw [this] at hb; exact absurd hb (by decide)
  subst hf
  refine ⟨i,⟨h1,put_same _ _ _,only⟩,fun u hu h3 => ?_⟩
  have hi : a i = out := by
    rcases h2 with h2 | h2
    · exact h2.1
    · exact absurd h2.2 (by decide)
  by_cases h4 : u = i
  · rw [h4]; exact hi
  · have h5 : P.adj u i = true := by
      rw [near, Bool.or_eq_true, beq_iff_eq] at h3
      rw [P.symm]; exact h3.resolve_left h4
    cases h6 : a u with
    | out => rfl
    | dark => exact absurd h6 (ha u hu)
    | light => exact absurd (put_same a i dark) (agree u hu i h1 h5 (by rw [put_other h4]; exact h6))

theorem Single.worth (h : Single P b x) : worth P left b = if left x then 1 else 0 := by
  have : (P.seats.any fun i => left i && b i == dark) = left x := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨u,h1,h2⟩
      rw [Bool.and_eq_true, beq_iff_eq] at h2
      rw [← h.2.2 u h1 h2.2]; exact h2.1
    · intro h1; exact ⟨x,h.1,by rw [h1, h.2.1]; rfl⟩
  rw [AssemblyBudget.worth, this]

/-- Two neighboring arrangements with one dark plaque each have it in the same seat. -/
theorem same_single (h : Stroke P a b) (ha : Single P a x) (hb : Single P b y) : x = y := by
  obtain ⟨i,f,⟨_,h2⟩,rfl⟩ := h
  by_cases h3 : x = i
  · subst h3
    rcases h2 with h2 | _
    · rw [ha.2.1] at h2; exact absurd h2.1 (by decide)
    · by_cases h4 : y = x
      · exact h4.symm
      · have := hb.2.1
        rw [put_other h4] at this
        exact (ha.2.2 y hb.1 this).symm
  · exact hb.2.2 x ha.1 (by rw [put_other h3]; exact ha.2.1)

/-- **The obstruction.** Any two seats on different sides have, together with their neighbors, more
than `K` seats. -/
def Apart (P : Panel) (left : Nat → Bool) (K : Nat) : Prop :=
  ∀ x, x ∈ P.seats → ∀ y, y ∈ P.seats → left x = true → left y = false →
    K < P.seats.countP fun u => near P x u || near P y u

/-- From an arrangement without dark plaques only one part can receive the first one. -/
theorem same_side (sep : Apart P left K) (ha : Legal P K a) (h0 : noDark P a = true)
    (h : Stroke P a b) (h' : Stroke P a c) (hb : noDark P b = false) (hc : noDark P c = false)
    (lb : Legal P K b) (lc : Legal P K c) : worth P left b = worth P left c := by
  obtain ⟨x,sx,nx⟩ := first_dark h h0 hb lb.1
  obtain ⟨y,sy,ny⟩ := first_dark h' h0 hc lc.1
  rw [sx.worth, sy.worth]
  have key : ∀ x y, x ∈ P.seats → y ∈ P.seats → (∀ u, u ∈ P.seats → near P x u = true → a u = out) →
      (∀ u, u ∈ P.seats → near P y u = true → a u = out) → left x = true → left y = false → False := by
    intro x y hx hy nx ny h1 h2
    have h3 := sep x hx y hy h1 h2
    have h4 : (P.seats.countP fun u => near P x u || near P y u) ≤ outs P a :=
      List.countP_mono_left fun u hu h5 => by
        rw [beq_iff_eq]
        rcases (Bool.or_eq_true _ _).mp h5 with h5 | h5
        · exact nx u hu h5
        · exact ny u hu h5
    have := ha.2
    omega
  cases h1 : left x <;> cases h2 : left y
  · rfl
  · exact (key y x sy.1 sx.1 ny nx h2 h1).elim
  · exact (key x y sx.1 sy.1 nx ny h1 h2).elim
  · rfl

theorem same_worth (h : Stroke P a b) (ha : Stroke P c a) (hb : Stroke P d b)
    (hc : noDark P c = true) (hd : noDark P d = true) (na : noDark P a = false)
    (nb : noDark P b = false) (la : Agree P a) (lb : Agree P b) :
    worth P left a = worth P left b := by
  obtain ⟨x,sx,_⟩ := first_dark ha hc na la
  obtain ⟨y,sy,_⟩ := first_dark hb hd nb lb
  rw [sx.worth, sy.worth, same_single h sx sy]

/-- **The score does not change** when a play is deformed with at most `K` plaques out. -/
theorem score_same (sep : Apart P left K) {α β : List Board}
    (h : Homotopic (Stroke P) (Legal P K) c α β) : Legal P K c → score P left c α = score P left c β := by
  induction h with
  | refl => intro _; rfl
  | symm _ ih => intro l; exact (ih l).symm
  | trans _ _ ih1 ih2 => intro l; exact (ih1 l).trans (ih2 l)
  | cons l _ _ ih => intro _; rw [score, score, ih l]
  | @back c d α _ _ =>
    intro _
    rw [score, score, ← Int.add_assoc]
    have : jump P left c d + jump P left d c = 0 := by
      unfold jump
      cases noDark P c <;> cases noDark P d <;> simp <;> omega
    rw [this, Int.zero_add]
  | @square c d e f α ld le lf cd de cf fe =>
    intro lc
    rw [score, score, score, score, ← Int.add_assoc, ← Int.add_assoc]
    congr 1
    unfold jump
    cases hc : noDark P c <;> cases hd : noDark P d <;> cases he : noDark P e <;>
      cases hf : noDark P f <;>
      simp only [Bool.false_eq_true, if_true, if_false, Int.zero_add, Int.add_zero]
    · have := same_side sep lf hf cf.symm fe hc he lc le
      rw [this]; omega
    · have := same_side sep le he de.symm fe.symm hd hf ld lf
      rw [this]
    · rw [same_worth (left := left) cd cf.symm de.symm hf he hc hd lc.1 ld.1]
    · have := same_side sep ld hd cd.symm de hc he lc le
      rw [this]; omega
    · rw [same_worth (left := left) cf cd.symm fe.symm hd he hc hf lc.1 lf.1]
    · exact same_side sep lc hc cd cf hd hf ld lf
    · rw [same_worth (left := left) de cd fe hc hf hd he ld.1 le.1]
    · omega
    · omega
    · rw [same_worth (left := left) fe cf de hc hd hf he lf.1 le.1]
    · omega

end

/-! ## Checking a script -/

section
variable {P : Panel} {K : Nat}

/-- A legal arrangement, as a test. -/
def legalTest (P : Panel) (K : Nat) (b : Board) : Bool :=
  (P.seats.all fun i => P.seats.all fun j => !(P.adj i j && b i == light && b j == dark)) &&
    decide (outs P b ≤ K)

/-- Every stroke of the script is possible and every arrangement after a stroke is legal. -/
def test (P : Panel) (K : Nat) : Board → Script → Bool
  | _, [] => true
  | b, (i,f) :: w => P.seats.contains i && ((b i == out) != (f == out)) && legalTest P K (put b i f) &&
      test P K (put b i f) w

theorem legal_of_test {b : Board} (h : legalTest P K b = true) : Legal P K b := by
  rw [legalTest, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun i hi j hj e h1 h2 => ?_,h.2⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h.1 i hi) j hj
  rw [e, h1, h2] at this
  exact absurd this (by decide)

theorem play_of_test : ∀ {w : Script} {b : Board}, Legal P K b → test P K b w = true →
    Play (Stroke P) (Legal P K) b (run b w) (after b w)
  | [], _, l, _ => .stop l
  | (i,f) :: w, b, l, h => by
    rw [test, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    have l' := legal_of_test h3
    refine .move l ⟨i,f,⟨by simpa using h1,?_⟩,rfl⟩ (play_of_test l' h4)
    cases e : b i <;> cases f <;> rw [e] at h2 <;> first | exact absurd h2 (by decide) | simp

theorem legal_start (P : Panel) (K : Nat) : Legal P K start := by
  refine ⟨fun _ _ _ _ _ _ => show light ≠ dark by decide,?_⟩
  have : outs P start = 0 := (List.countP_eq_zero _).mpr fun _ _ =>
    show ¬ (light == out) = true by decide
  omega

theorem score_append (left : Nat → Bool) : ∀ {α β : List Board} {a b : Board},
    Play (Stroke P) (Legal P K) a α b → score P left a (α ++ β) = score P left a α + score P left b β
  | [], β, a, b, h => by cases h; simp [score]
  | c :: α, β, a, b, h => by
    cases h with
    | move _ _ h =>
      rw [List.cons_append, score, score, score_append left h, Int.add_assoc]

end

/-! ## Eight plaques -/

/-- The panel of the note, two rows and four columns. The seats 1 to 8 of the note are 0 to 7. -/
def eight : Panel := grid 2 4

/-- The left half, the first two columns. -/
def leftHalf (u : Nat) : Bool := decide (u < 4)

/-- The script of the note that places the dark faces in ascending order, and its mirror image. -/
def upScript : Script :=
  [(0,out),(1,out),(2,out),(0,dark),(3,out),(1,dark),(4,out),(2,dark),(5,out),(3,dark),(6,out),
    (4,dark),(7,out),(5,dark),(6,dark),(7,dark)]
def downScript : Script := upScript.map fun s => (7 - s.1,s.2)

/-- The two plays, as lists of arrangements. -/
def up : List Board := run start upScript
def down : List Board := run start downScript

theorem after_up : after start upScript = finish eight := by
  funext u
  rcases Nat.lt_or_ge u 8 with h | h
  · have : ∀ u, u < 8 → after start upScript u = finish eight u := by decide
    exact this u h
  · have h1 : u ∉ eight.seats := fun h2 => by have := List.mem_range.mp h2; omega
    rw [finish, if_neg h1]
    simp only [upScript, after]
    repeat rw [put_other (by omega)]
    rfl
theorem after_down : after start downScript = finish eight := by
  funext u
  rcases Nat.lt_or_ge u 8 with h | h
  · have : ∀ u, u < 8 → after start downScript u = finish eight u := by decide
    exact this u h
  · have h1 : u ∉ eight.seats := fun h2 => by have := List.mem_range.mp h2; omega
    rw [finish, if_neg h1]
    simp only [downScript, upScript, after, List.map]
    repeat rw [put_other (by omega)]
    rfl

/-- **Three free seats are enough to turn all eight plaques**, in 16 strokes, by either script. -/
theorem three_enough : Play (Stroke eight) (Legal eight 3) start up (finish eight) ∧
    Play (Stroke eight) (Legal eight 3) start down (finish eight) ∧
    up.length = 16 ∧ down.length = 16 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · rw [← after_up]; exact play_of_test (legal_start _ _) (by decide)
  · rw [← after_down]; exact play_of_test (legal_start _ _) (by decide)

/-- **Two free seats are not enough** to get there at all. -/
theorem two_not_enough : ¬ Path (Stroke eight) (Legal eight 2) start (finish eight) := by
  rintro ⟨α,h⟩
  have h0 : noDark eight start = true := by decide
  have h1 : ¬ noDark eight (finish eight) = true := by decide
  obtain ⟨_,a,b,_,_,p,s,ha,hb,q⟩ := h.crosses (fun b => noDark eight b = true) h0 h1
  obtain ⟨x,sx,nx⟩ := first_dark s ha (by simpa using hb) q.first.1
  have three : ∀ x, x < 8 → 2 < eight.seats.countP fun u => near eight x u := by decide
  have h2 := three x (List.mem_range.mp sx.1)
  have h3 : (eight.seats.countP fun u => near eight x u) ≤ outs eight a :=
    List.countP_mono_left fun u hu h4 => by rw [beq_iff_eq]; exact nx u hu h4
  have := p.last.2
  omega

/-- Two seats in different halves have, together with their neighbors, at least six seats. -/
theorem eight_apart : Apart eight leftHalf 5 := by
  have h : ∀ x, x < 8 → ∀ y, y < 8 → leftHalf x = true → leftHalf y = false →
    5 < eight.seats.countP fun u => near eight x u || near eight y u := by decide
  intro x hx y hy
  exact h x (List.mem_range.mp hx) y (List.mem_range.mp hy)

theorem score_up : score eight leftHalf start up = 1 := by decide
theorem score_down : score eight leftHalf start down = 0 := by decide

theorem legal_more {P : Panel} {K K' : Nat} (h : K ≤ K') (b : Board) (l : Legal P K b) :
    Legal P K' b := ⟨l.1,Nat.le_trans l.2 h⟩

/-- **Five free seats are not enough to exchange the two scripts**, whatever detours are made. -/
theorem five_not_enough {K : Nat} (h : K ≤ 5) :
    ¬ Homotopic (Stroke eight) (Legal eight K) start up down := by
  intro H
  have H := H.mono (legal_more h) (fun _ _ _ _ s => s) (legal_start _ _)
  have := score_same eight_apart H (legal_start _ _)
  rw [score_up, score_down] at this
  exact absurd this (by decide)

/-- **Six free seats are enough.** -/
theorem six_enough {K : Nat} (h : 6 ≤ K) : Homotopic (Stroke eight) (Legal eight K) start up down := by
  have a : Homotopic (Stroke eight) (Legal eight 6) start (sweep eight) (sweepBack eight) :=
    sweeps_exchange (m := 2) (by decide) 4
  have e1 : script eight start eight.seats = upScript := by decide
  have e2 : script eight start eight.seats.reverse = lifts [5,6,7] ++ downScript.drop 3 := by decide
  have e3 : downScript = lifts [7,6,5] ++ downScript.drop 3 := by decide
  rw [sweep, sweepBack, e1, e2] at a
  have r : Ready eight 6 start [5,6,7] :=
    ⟨(legal_start eight 6).1,by decide,fun u hu => ⟨by revert u; decide,rfl⟩,by decide⟩
  have b := lifts_perm (L' := [7,6,5]) (by decide) r (downScript.drop 3)
  rw [← e3] at b
  exact (a.trans b).mono (legal_more h) (fun _ _ _ _ s => s) (legal_start _ _)

/-- **The exact number.** The ascending script can be deformed into the descending one exactly if at
least six seats may be free at the same time. -/
theorem exchange_iff {K : Nat} : Homotopic (Stroke eight) (Legal eight K) start up down ↔ 6 ≤ K := by
  constructor
  · intro H
    rcases Nat.lt_or_ge K 6 with h | h
    · exact absurd H (five_not_enough (by omega))
    · exact h
  · exact six_enough

/-- A play `n` times in a row. -/
def times (n : Nat) (α : List Board) : List Board := (List.replicate n α).join

/-- **A loop that stays.** Some closed play with three free seats, the ascending script followed by
the descending one played backwards, never becomes trivial with five: different numbers of rounds
cannot be deformed into each other. -/
theorem loop_stays : ∃ β, Play (Stroke eight) (Legal eight 3) (finish eight) β start ∧
    Homotopic (Stroke eight) (Legal eight 3) start (down ++ β) [] ∧
    ∀ n k, n ≠ k →
      ¬ Homotopic (Stroke eight) (Legal eight 5) start (times n (up ++ β)) (times k (up ++ β)) := by
  obtain ⟨pu,pd,_⟩ := three_enough
  obtain ⟨β,h1,h2,_⟩ := pd.reverse Stroke.symm
  refine ⟨β,h1,h2,fun n k hnk H => hnk ?_⟩
  have s1 := score_same eight_apart (h2.mono (legal_more (by decide)) (fun _ _ _ _ s => s)
    (legal_start _ _)) (legal_start _ _)
  rw [score_append leftHalf pd, score_down] at s1
  have s2 : score eight leftHalf start (up ++ β) = 1 := by
    rw [score_append leftHalf pu, score_up]
    have : score eight leftHalf start [] = 0 := rfl
    omega
  have s3 : ∀ n, score eight leftHalf start (times n (up ++ β)) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : times (n+1) (up ++ β) = (up ++ β) ++ times n (up ++ β) := rfl
      rw [this, score_append leftHalf (pu.append h1), s2, ih]; omega
  have := score_same eight_apart H (legal_start _ _)
  rw [s3, s3] at this
  omega

end AssemblyBudget
