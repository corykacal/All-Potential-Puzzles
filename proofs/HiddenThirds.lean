import PairGates
/-!
Two hidden bars for every three switches.
A machine with k switches of two positions each, k at least three, and m hidden straight bars
whose visible rule is "at least one switch is on" has 2k <= 3m. Pair rules and track lengths
are arbitrary. See research/bars/hidden_two_thirds.md for the same argument in words.
-/

namespace PairGates

/-! ## Counting with lists -/

theorem length_le_of_nodup {T : Type} (a : List T) : ∀ b : List T, a.Nodup →
    (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length := by
  letI : DecidableEq T := Classical.typeDecidableEq T
  induction a with
  | nil => intro b _ _; exact Nat.zero_le _
  | cons x a ih =>
    intro b nd sub
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have mx := sub x (List.mem_cons_self _ _)
    have := ih (b.erase x) nd (fun y hy => by
      have ne : y ≠ x := fun e => out (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy)))
    have len := List.length_erase_of_mem mx
    have pos := List.length_pos_of_mem mx
    rw [List.length_cons]
    omega

/-! ## The facts about hidden poses that the count uses -/

/-- `Q i j p` says that the hidden bars can stand at `p` with every switch other than `i` and `j`
off. `Stop i b x` says that switch `i` blocks position `x` of hidden bar `b` while it is off. -/
structure Frame (V H : Type) (Q : V → V → (H → Nat) → Prop) (Stop : V → H → Nat → Prop) :
    Prop where
  start : ∀ i, ∃ p, Q i i p
  left : ∀ {i p} j, Q i i p → Q i j p
  right : ∀ {j p} i, Q j j p → Q i j p
  joined : ∀ {i j p q} b x, Q i j p → Q i j q → p b ≤ x → x ≤ q b → ∃ r, Q i j r ∧ r b = x
  clear : ∀ {i j e p} b, e ≠ i → e ≠ j → Q i j p → ¬Stop e b (p b)
  stuck : ∀ {i p}, Q i i p → ∃ b, Stop i b (p b)
  turn : ∀ {i j p}, i ≠ j → Q i j p → Q j j p ∨ ∃ b, Stop i b (p b)

/-- `y` lies beyond `x` at the upper end (`true`) or at the lower end (`false`). -/
def Beyond : Bool → Nat → Nat → Prop
  | true, x, y => x < y
  | false, x, y => y < x

theorem Beyond.irrefl {c : Bool} {x : Nat} (h : Beyond c x x) : False := by
  cases c <;> exact Nat.lt_irrefl _ h

theorem Beyond.asymm {c : Bool} {x y : Nat} (h : Beyond c x y) (k : Beyond c y x) : False := by
  cases c <;> exact Nat.lt_asymm h k

variable {V H : Type} {Q : V → V → (H → Nat) → Prop} {Stop : V → H → Nat → Prop}
variable {i j l e : V} {b d : H} {c : Bool} {p q r : H → Nat} {x y : Nat}

/-- Position `x` of bar `b` lies beyond every pose that shows one switch other than `i`. -/
def Outside (Q : V → V → (H → Nat) → Prop) (i : V) (b : H) (c : Bool) (x : Nat) : Prop :=
  ∀ l, l ≠ i → ∀ q, Q l l q → Beyond c (q b) x

/-- Switch `i` uses an end of bar `b`. -/
def Uses (Q : V → V → (H → Nat) → Prop) (Stop : V → H → Nat → Prop) (i : V) (b : H) (c : Bool) :
    Prop := ∃ p, Q i i p ∧ Stop i b (p b) ∧ Outside Q i b c (p b)

/-- A single switch uses only one end. -/
def Single (Q : V → V → (H → Nat) → Prop) (Stop : V → H → Nat → Prop) (i : V) : Prop :=
  ∀ b c b' c', Uses Q Stop i b c → Uses Q Stop i b' c' → b = b' ∧ c = c'

/-- A pose on the way between `i` and `j` at which `i` blocks an end of bar `d`. -/
def Yield (Q : V → V → (H → Nat) → Prop) (Stop : V → H → Nat → Prop) (i j : V) (d : H)
    (c : Bool) : Prop := ∃ r, Q i j r ∧ Stop i d (r d) ∧ Outside Q i d c (r d)

/-- Values between two poses of a connected set occur, in either direction. -/
theorem Frame.between (f : Frame V H Q Stop) (hp : Q i j p) (hq : Q i j q)
    (h1 : Beyond c (p b) x) (h2 : Beyond c x (q b) ∨ x = q b) : ∃ r, Q i j r ∧ r b = x := by
  cases c with
  | true =>
    have h1 : p b < x := h1
    have h2 : x < q b ∨ x = q b := h2
    exact f.joined b x hp hq (by omega) (by omega)
  | false =>
    have h1 : x < p b := h1
    have h2 : q b < x ∨ x = q b := h2
    exact f.joined b x hq hp (by omega) (by omega)

/-- A blocked position lies outside all poses of the other switches. -/
theorem Frame.side (f : Frame V H Q Stop) (s : Stop i b x) : ∃ c, Outside Q i b c x := by
  apply Classical.byContradiction
  intro none
  have high : ∃ l, l ≠ i ∧ ∃ q, Q l l q ∧ x ≤ q b := Classical.byContradiction fun n =>
    none ⟨true,fun l nl q hq => Nat.lt_of_not_le fun le => n ⟨l,nl,q,hq,le⟩⟩
  have low : ∃ l, l ≠ i ∧ ∃ q, Q l l q ∧ q b ≤ x := Classical.byContradiction fun n =>
    none ⟨false,fun l nl q hq => Nat.lt_of_not_le fun le => n ⟨l,nl,q,hq,le⟩⟩
  obtain ⟨l,nl,q,hq,le⟩ := high
  obtain ⟨m,nm,p,hp,ge⟩ := low
  obtain ⟨r,hr,e⟩ := f.joined b x (f.left l hp) (f.right m hq) ge le
  exact f.clear b (Ne.symm nm) (Ne.symm nl) hr (e ▸ s)

theorem Frame.uses (f : Frame V H Q Stop) (hp : Q i i p) :
    ∃ b c, Uses Q Stop i b c ∧ Outside Q i b c (p b) := by
  obtain ⟨b,s⟩ := f.stuck hp
  obtain ⟨c,o⟩ := f.side s
  exact ⟨b,c,⟨p,hp,s,o⟩,o⟩

/-- No end is used twice. -/
theorem uses_unique (h : Uses Q Stop i b c) (k : Uses Q Stop j b c) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,hp,_,op⟩ := h
  obtain ⟨q,hq,_,oq⟩ := k
  exact (op j (Ne.symm ne) q hq).asymm (oq i ne p hp)

theorem Frame.single (f : Frame V H Q Stop) (s : Single Q Stop i) (u : Uses Q Stop i b c)
    (hp : Q i i p) : Outside Q i b c (p b) := by
  obtain ⟨b',c',u',o⟩ := f.uses hp
  obtain ⟨e,e'⟩ := s _ _ _ _ u u'
  subst e; subst e'
  exact o

/-- A bar with single switches at both ends sends one of them to another bar. -/
theorem Frame.yields (f : Frame V H Q Stop) (il : l ≠ i) (jl : l ≠ j)
    (si : Single Q Stop i) (sj : Single Q Stop j) (ui : Uses Q Stop i b false)
    (uj : Uses Q Stop j b true) : ∃ d c, d ≠ b ∧ Yield Q Stop i j d c := by
  have ij : i ≠ j := by
    intro e; subst e
    exact Bool.noConfusion (si _ _ _ _ ui uj).2
  obtain ⟨p,hp⟩ := f.start i
  obtain ⟨q,hq⟩ := f.start j
  obtain ⟨m,hm⟩ := f.start l
  have lo : p b < m b := f.single si ui hp l il m hm
  have hi : m b < q b := f.single sj uj hq l jl m hm
  obtain ⟨r,hr,at'⟩ := f.joined b (m b) (f.left j hp) (f.right i hq) (by omega) (by omega)
  rcases f.turn ij hr with k | ⟨d,s⟩
  · have : m b < r b := f.single sj uj k l jl m hm
    omega
  · obtain ⟨c,o⟩ := f.side s
    refine ⟨d,c,?_,r,hr,s,o⟩
    intro e; subst e
    rw [at'] at s
    exact f.clear d (Ne.symm il) (Ne.symm il) hm s

/-- No further switch uses the end that was sent there. -/
theorem Frame.unused (f : Frame V H Q Stop) (y : Yield Q Stop i j d c) (ei : e ≠ i)
    (ej : e ≠ j) : ¬Uses Q Stop e d c := by
  intro ⟨a,ha,s,o⟩
  obtain ⟨r,hr,_,out⟩ := y
  obtain ⟨p,hp⟩ := f.start i
  obtain ⟨t,ht,at'⟩ := f.between (f.left j hp) hr (o i (Ne.symm ei) p hp)
    (Or.inl (out e ei a ha))
  exact f.clear d ei ej ht (at' ▸ s)

/-- Two bars never send switches to the same end. -/
theorem Frame.apart (f : Frame V H Q Stop) {i' j' : V} (y : Yield Q Stop i j d c)
    (y' : Yield Q Stop i' j' d c) (h1 : i ≠ i') (h2 : i ≠ j') (h3 : i' ≠ j) : False := by
  obtain ⟨r,hr,s,o⟩ := y
  obtain ⟨r',hr',s',o'⟩ := y'
  obtain ⟨p,hp⟩ := f.start i
  obtain ⟨p',hp'⟩ := f.start i'
  have a := o i' (Ne.symm h1) p' hp'
  have a' := o' i h1 p hp
  by_cases k : Beyond c (r d) (r' d) ∨ r d = r' d
  · obtain ⟨t,ht,e⟩ := f.between (f.left j' hp') hr' a k
    exact f.clear d h1 h2 ht (e ▸ s)
  · have k' : Beyond c (r' d) (r d) := by
      cases c with
      | true => have : ¬(r d < r' d ∨ r d = r' d) := k; show r' d < r d; omega
      | false => have : ¬(r' d < r d ∨ r d = r' d) := k; show r d < r' d; omega
    obtain ⟨t,ht,e⟩ := f.between (f.left j hp) hr a' (Or.inl k')
    exact f.clear d (Ne.symm h1) h3 ht (e ▸ s')

/-! ## Every switch owns two of the three tokens of a bar -/

/-- A bar has one token for each end and a spare one. A switch owns the ends it uses. A single
switch also owns the spare token of its bar. If both ends of a bar are used by single switches,
the lower one takes the unused end that it is sent to instead. -/
inductive Owns (Q : V → V → (H → Nat) → Prop) (Stop : V → H → Nat → Prop) (i : V) :
    H × Option Bool → Prop where
  | finish {b c} : Uses Q Stop i b c → Owns Q Stop i (b,some c)
  | spare {b c} : Single Q Stop i → Uses Q Stop i b c →
      (c = false → ∀ j, Single Q Stop j → ¬Uses Q Stop j b true) → Owns Q Stop i (b,none)
  | sent {b j d c} : Single Q Stop i → Uses Q Stop i b false → Single Q Stop j →
      Uses Q Stop j b true → d ≠ b → Yield Q Stop i j d c → Owns Q Stop i (d,some c)

theorem Frame.never_used (f : Frame V H Q Stop) (si : Single Q Stop i)
    (ui : Uses Q Stop i b false) (sj : Single Q Stop j) (uj : Uses Q Stop j b true) (ne : d ≠ b)
    (y : Yield Q Stop i j d c) : ¬Uses Q Stop e d c := by
  intro u
  by_cases h : e = i
  · subst h; exact ne (si _ _ _ _ u ui).1
  by_cases k : e = j
  · subst k; exact ne (sj _ _ _ _ u uj).1
  · exact f.unused y h k u

/-- No token has two owners. -/
theorem Frame.owner (f : Frame V H Q Stop) {t : H × Option Bool} (h : Owns Q Stop i t)
    (k : Owns Q Stop e t) : i = e := by
  cases h with
  | finish u => cases k with
    | finish u' => exact uses_unique u u'
    | sent si ui sj uj ne y => exact (f.never_used si ui sj uj ne y u).elim
  | @spare b c s u n =>
    generalize eq : (b,(none : Option Bool)) = t at k
    cases k with
    | finish => cases eq
    | sent => cases eq
    | @spare b' c' s' u' n' =>
      cases eq
      by_cases same : c = c'
      · subst same; exact uses_unique u u'
      · cases c with
        | false => cases c' with
          | false => exact absurd rfl same
          | true => exact (n rfl e s' u').elim
        | true => cases c' with
          | false => exact (n' rfl i s u).elim
          | true => exact absurd rfl same
  | @sent b j d c si ui sj uj ne y =>
    generalize eq : (d,some c) = t at k
    cases k with
    | finish u => cases eq; exact (f.never_used si ui sj uj ne y u).elim
    | spare => cases eq
    | @sent b' j' d' c' si' ui' sj' uj' ne' y' =>
      cases eq
      apply Classical.byContradiction
      intro other
      have bars : b ≠ b' := by
        intro e; subst e
        exact other (uses_unique ui ui')
      refine f.apart y y' other ?_ ?_
      · intro e; subst e; exact bars (si _ _ _ _ ui uj').1
      · intro e; subst e; exact bars (si' _ _ _ _ ui' uj).1.symm

/-- Every switch owns two tokens. -/
theorem Frame.two (f : Frame V H Q Stop) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j) (i : V) :
    ∃ t u, t ≠ u ∧ Owns Q Stop i t ∧ Owns Q Stop i u := by
  obtain ⟨p,hp⟩ := f.start i
  obtain ⟨b,c,u,_⟩ := f.uses hp
  by_cases s : Single Q Stop i
  · by_cases lone : c = false → ∀ j, Single Q Stop j → ¬Uses Q Stop j b true
    · exact ⟨(b,some c),(b,none),(fun e => by cases e),.finish u,.spare s u lone⟩
    · have : c = false ∧ ∃ j, Single Q Stop j ∧ Uses Q Stop j b true := by
        apply Classical.byContradiction
        intro n
        exact lone fun hc j sj uj => n ⟨hc,j,sj,uj⟩
      obtain ⟨hc,j,sj,uj⟩ := this
      subst hc
      obtain ⟨l,li,lj⟩ := third i j
      obtain ⟨d,c,ne,y⟩ := f.yields li lj s sj u uj
      exact ⟨(b,some false),(d,some c),(fun e => ne (Prod.mk.inj e).1.symm),.finish u,.sent s u sj uj ne y⟩
  · have : ∃ b' c', Uses Q Stop i b' c' ∧ (b,some c) ≠ (b',some c') := by
      apply Classical.byContradiction
      intro n
      have only : ∀ b' c', Uses Q Stop i b' c' → b = b' ∧ c = c' := by
        intro b' c' u'
        apply Classical.byContradiction
        intro k
        exact n ⟨b',c',u',fun e => k (by cases e; exact ⟨rfl,rfl⟩)⟩
      apply s
      intro b1 c1 b2 c2 u1 u2
      obtain ⟨e1,e2⟩ := only _ _ u1
      obtain ⟨e3,e4⟩ := only _ _ u2
      exact ⟨e1.symm.trans e3,e2.symm.trans e4⟩
    obtain ⟨b',c',u',ne⟩ := this
    exact ⟨(b,some c),(b',some c'),ne,.finish u,.finish u'⟩

/-- The count. Distinct switches own distinct pairs of tokens. -/
theorem Frame.count (f : Frame V H Q Stop) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (switches : List V) (once : switches.Nodup) (bars : List H) (all : ∀ b, b ∈ bars) :
    2*switches.length ≤ 3*bars.length := by
  have two := f.two third
  let t : V → H × Option Bool := fun i => Classical.choose (two i)
  have ht : ∀ i, ∃ u, t i ≠ u ∧ Owns Q Stop i (t i) ∧ Owns Q Stop i u :=
    fun i => Classical.choose_spec (two i)
  let u : V → H × Option Bool := fun i => Classical.choose (ht i)
  have hu : ∀ i, t i ≠ u i ∧ Owns Q Stop i (t i) ∧ Owns Q Stop i (u i) :=
    fun i => Classical.choose_spec (ht i)
  have nd : (switches.map t ++ switches.map u).Nodup := by
    refine List.pairwise_append.mpr ⟨once.map _ ?_,once.map _ ?_,?_⟩
    · intro a b ne e
      exact ne (f.owner (hu a).2.1 (by rw [e]; exact (hu b).2.1))
    · intro a b ne e
      exact ne (f.owner (hu a).2.2 (by rw [e]; exact (hu b).2.2))
    · intro x hx y hy e
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      have : a = b := f.owner (hu a).2.1 (by rw [e]; exact (hu b).2.2)
      subst this
      exact (hu a).1 e
  have := length_le_of_nodup _
    (bars.map (fun b => (b,(none : Option Bool))) ++ (bars.map (fun b => (b,some false)) ++
      bars.map (fun b => (b,some true)))) nd (by
    intro ⟨b,o⟩ _
    rw [List.mem_append,List.mem_append,List.mem_map,List.mem_map,List.mem_map]
    cases o with
    | none => exact Or.inl ⟨b,all b,rfl⟩
    | some c => cases c with
      | false => exact Or.inr (Or.inl ⟨b,all b,rfl⟩)
      | true => exact Or.inr (Or.inr ⟨b,all b,rfl⟩))
  simp only [List.length_append,List.length_map] at this
  omega

/-! ## Machines with hidden bars -/

/-- The switches are the visible bars. All bars of `H` are hidden. -/
def switches {V : Type} (H : Type) (on : V → Nat → Bool) : View V (V ⊕ H) where
  bar := .inl
  on := on
  apart := fun _ _ h => Sum.inl.inj h

variable {M : Machine (V ⊕ H)} {on : V → Nat → Bool}

/-- The hidden bars can stand at `r` with every switch other than `i` and `j` off. -/
def Poses (M : Machine (V ⊕ H)) (on : V → Nat → Bool) (i j : V) (r : H → Nat) : Prop :=
  ∃ p, M.Legal p ∧ (∀ e, e ≠ i → e ≠ j → (switches H on).read p e = false) ∧
    ∀ b, r b = p (.inr b)

/-- No legal pose has switch `i` off and hidden bar `b` at `x`. -/
def Blocks (M : Machine (V ⊕ H)) (on : V → Nat → Bool) (i : V) (b : H) (x : Nat) : Prop :=
  ¬∃ p, M.Legal p ∧ (switches H on).read p i = false ∧ p (.inr b) = x

theorem legal_put {I : Type} [DecidableEq I] {M : Machine I} {p : I → Nat} {i : I} {a : Nat}
    (lp : M.Legal p) (low : a ≤ M.top i)
    (fit : ∀ j, j ≠ i → M.ok i j a (p j) ∧ M.ok j i (p j) a) : M.Legal (put i a p) := by
  refine ⟨fun j => ?_,fun j k ne => ?_⟩
  · by_cases h : j = i
    · subst h; rw [put_same]; exact low
    · rw [put_other h]; exact lp.low j
  · by_cases h : j = i
    · subst h; rw [put_same,put_other (Ne.symm ne)]; exact (fit k (Ne.symm ne)).1
    · by_cases g : k = i
      · subst g; rw [put_same,put_other ne]; exact (fit j ne).2
      · rw [put_other h,put_other g]; exact lp.fit j k ne

/-- Every nonempty set of switches can be exactly the set of switches that are on. -/
theorem shown (h : Realizes M (switches H on) Some) (T : V → Prop) (ne : ∃ v, T v) :
    ∃ p, M.Legal p ∧ (∀ e, T e → (switches H on).read p e = true) ∧
      ∀ e, ¬T e → (switches H on).read p e = false := by
  letI : DecidablePred T := fun _ => Classical.propDecidable _
  obtain ⟨v,hv⟩ := ne
  obtain ⟨p,lp,hp⟩ := h.full (s := fun e => decide (T e)) ⟨v,decide_eq_true hv⟩
  exact ⟨p,lp,fun e t => (congrFun hp e).trans (decide_eq_true t),
    fun e t => (congrFun hp e).trans (decide_eq_false t)⟩

/-- A switch with two positions stands where its reading says. -/
theorem pinned (two : ∀ v, M.top (.inl v) ≤ 1) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : Realizes M (switches H on) Some) {p q : V ⊕ H → Nat} {v : V} (lp : M.Legal p)
    (lq : M.Legal q) (e : (switches H on).read p v = (switches H on).read q v) :
    p (.inl v) = q (.inl v) := by
  cases k : (switches H on).read p v with
  | false =>
    obtain ⟨r,lr,yes,_⟩ := shown h (· = v) ⟨v,rfl⟩
    exact rigid (d := switches H on) (two v) lp lq lr e (by rw [yes v rfl,k]; decide)
  | true =>
    obtain ⟨l,lv,_⟩ := third v v
    obtain ⟨r,lr,_,no⟩ := shown h (· = l) ⟨l,rfl⟩
    exact rigid (d := switches H on) (two v) lp lq lr e (by rw [no v (Ne.symm lv),k]; decide)

/-- A switch can be turned off in place unless it blocks a hidden bar. -/
theorem turn_off (two : ∀ v, M.top (.inl v) ≤ 1) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : Realizes M (switches H on) Some) {p : V ⊕ H → Nat} {i : V} (lp : M.Legal p)
    (free : ∀ b, ¬Blocks M on i b (p (.inr b))) :
    ∃ q, M.Legal q ∧ (switches H on).read q i = false ∧
      (∀ e, e ≠ i → (switches H on).read q e = (switches H on).read p e) ∧
      ∀ b, q (.inr b) = p (.inr b) := by
  letI : DecidableEq (V ⊕ H) := Classical.typeDecidableEq _
  obtain ⟨l,li,_⟩ := third i i
  obtain ⟨z,lz,_,zi⟩ := shown h (· = l) ⟨l,rfl⟩
  have zi := zi i (Ne.symm li)
  have at' : ∀ {x}, M.Legal x → (switches H on).read x i = false → x (.inl i) = z (.inl i) :=
    fun lx hx => pinned two third h lx lz (hx.trans zi.symm)
  refine ⟨put (.inl i) (z (.inl i)) p,legal_put lp (lz.low _) ?_,?_,?_,?_⟩
  · intro j ne
    -- each pair stands this way in some legal pose
    have pair : ∃ x, M.Legal x ∧ (switches H on).read x i = false ∧ x j = p j := by
      cases j with
      | inr b => exact Classical.byContradiction (free b)
      | inl w =>
        have wi : w ≠ i := fun e => ne (by rw [e])
        cases k : (switches H on).read p w with
        | true =>
          obtain ⟨x,lx,yes,no⟩ := shown h (· = w) ⟨w,rfl⟩
          exact ⟨x,lx,no i (Ne.symm wi),pinned two third h lx lp ((yes w rfl).trans k.symm)⟩
        | false =>
          obtain ⟨t,ti,tw⟩ := third i w
          obtain ⟨x,lx,_,no⟩ := shown h (· = t) ⟨t,rfl⟩
          exact ⟨x,lx,no i (Ne.symm ti),
            pinned two third h lx lp ((no w (Ne.symm tw)).trans k.symm)⟩
    obtain ⟨x,lx,hx,e⟩ := pair
    have a := lx.fit _ _ (Ne.symm ne)
    have b := lx.fit _ _ ne
    rw [at' lx hx,e] at a b
    exact ⟨a,b⟩
  · show on i (put (.inl i) _ p (.inl i)) = false
    rw [put_same]; exact zi
  · intro e ne
    show on e (put (.inl i) _ p (.inl e)) = on e (p (.inl e))
    rw [put_other (fun c => ne (Sum.inl.inj c))]
  · intro b
    exact put_other (fun c => by cases c) _ _

/-- While only two switches may be on, each hidden bar passes through all values in between. -/
theorem between (h : Realizes M (switches H on) Some) {p q : V ⊕ H → Nat} {i j : V}
    (lp : M.Legal p) (lq : M.Legal q)
    (op : ∀ e, e ≠ i → e ≠ j → (switches H on).read p e = false)
    (oq : ∀ e, e ≠ i → e ≠ j → (switches H on).read q e = false) (b : H) (x : Nat)
    (lo : p (.inr b) ≤ x) (hi : x ≤ q (.inr b)) :
    ∃ r, M.Legal r ∧ (∀ e, e ≠ i → e ≠ j → (switches H on).read r e = false) ∧
      r (.inr b) = x := by
  obtain ⟨z,lz,yes,no⟩ := shown h (fun e => e = i ∨ e = j) ⟨i,Or.inl rfl⟩
  have zo : ∀ e, e ≠ i → e ≠ j → (switches H on).read z e = false :=
    fun e a b => no e (fun c => c.elim a b)
  -- from any such pose to the one with both switches on
  have hub : ∀ p, M.Legal p → (∀ e, e ≠ i → e ≠ j → (switches H on).read p e = false) →
      (p (.inr b) ≤ x ∧ x ≤ z (.inr b)) ∨ (z (.inr b) ≤ x ∧ x ≤ p (.inr b)) →
      ∃ r, M.Legal r ∧ (∀ e, e ≠ i → e ≠ j → (switches H on).read r e = false) ∧
        r (.inr b) = x := by
    intro p lp op range
    by_cases same : (switches H on).read p = (switches H on).read z
    · obtain ⟨r,lr,hr,e⟩ := sweep lp (h.joined lp lz same) (.inr b) x range
      exact ⟨r,lr,fun e a c => by rw [hr]; exact op e a c,e⟩
    · have flip : ∃ v, Flip v ((switches H on).read p) ((switches H on).read z) := by
        have rest : ∀ v w, (∀ e, e ≠ v → e ≠ w → (switches H on).read p e = false) →
            (∀ e, e ≠ v → e ≠ w → (switches H on).read z e = false) →
            (switches H on).read z v = true → (switches H on).read z w = true →
            (switches H on).read p v = true → (switches H on).read p w = false →
            Flip w ((switches H on).read p) ((switches H on).read z) := by
          intro v w a c zv zw pv pw
          refine ⟨by rw [zw,pw]; decide,fun e ne => ?_⟩
          by_cases k : e = v
          · rw [k,zv,pv]
          · rw [a e k ne,c e k ne]
        have zi := yes i (Or.inl rfl)
        have zj := yes j (Or.inr rfl)
        cases pi : (switches H on).read p i with
        | true => cases pj : (switches H on).read p j with
          | true =>
            exfalso; apply same; funext e
            by_cases k : e = i
            · rw [k,pi,zi]
            by_cases g : e = j
            · rw [g,pj,zj]
            · rw [op e k g,zo e k g]
          | false => exact ⟨j,rest i j op zo zi zj pi pj⟩
        | false => cases pj : (switches H on).read p j with
          | true => exact ⟨i,rest j i (fun e a c => op e c a) (fun e a c => zo e c a) zj zi pj pi⟩
          | false =>
            obtain ⟨v,hv⟩ := h.sound lp
            by_cases k : v = i
            · rw [k,pi] at hv; cases hv
            by_cases g : v = j
            · rw [g,pj] at hv; cases hv
            · rw [op v k g] at hv; cases hv
      obtain ⟨v,f⟩ := flip
      obtain ⟨p1,q1,l1,l2,h1,h2,m⟩ := h.cross (h.sound lp) (h.sound lz) f
      have e : q1 (.inr b) = p1 (.inr b) := m.rest _ (fun c => by cases c)
      by_cases k : (p (.inr b) ≤ x ∧ x ≤ p1 (.inr b)) ∨ (p1 (.inr b) ≤ x ∧ x ≤ p (.inr b))
      · obtain ⟨r,lr,hr,e⟩ := sweep lp (h.joined lp l1 h1.symm) (.inr b) x k
        exact ⟨r,lr,fun e a c => by rw [hr]; exact op e a c,e⟩
      · obtain ⟨r,lr,hr,e⟩ := sweep l2 (h.joined l2 lz h2) (.inr b) x (by omega)
        exact ⟨r,lr,fun e a c => by rw [hr,h2]; exact zo e a c,e⟩
  by_cases k : x ≤ z (.inr b)
  · exact hub p lp op (Or.inl ⟨lo,k⟩)
  · exact hub q lq oq (Or.inr ⟨by omega,hi⟩)

/-- An exact machine with two-position switches has all the properties used in the count. -/
theorem exact_frame (two : ∀ v, M.top (.inl v) ≤ 1) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : Realizes M (switches H on) Some) : Frame V H (Poses M on) (Blocks M on) where
  start i := by
    obtain ⟨p,lp,_,no⟩ := shown h (· = i) ⟨i,rfl⟩
    exact ⟨fun b => p (.inr b),p,lp,fun e ne _ => no e ne,fun _ => rfl⟩
  left j hp := by
    obtain ⟨p,lp,off,e⟩ := hp
    exact ⟨p,lp,fun e ne _ => off e ne ne,e⟩
  right i hp := by
    obtain ⟨p,lp,off,e⟩ := hp
    exact ⟨p,lp,fun e _ ne => off e ne ne,e⟩
  joined b x hp hq lo hi := by
    obtain ⟨p,lp,op,ep⟩ := hp
    obtain ⟨q,lq,oq,eq⟩ := hq
    rw [ep] at lo
    rw [eq] at hi
    obtain ⟨r,lr,off,er⟩ := between h lp lq op oq b x lo hi
    exact ⟨fun b => r (.inr b),⟨r,lr,off,fun _ => rfl⟩,er⟩
  clear b ei ej hp s := by
    obtain ⟨p,lp,off,e⟩ := hp
    exact s ⟨p,lp,off _ ei ej,(e b).symm⟩
  stuck := by
    intro i r hp
    obtain ⟨p,lp,off,e⟩ := hp
    apply Classical.byContradiction
    intro n
    obtain ⟨q,lq,oi,oe,_⟩ := turn_off two third h lp (fun b s => n ⟨b,by rw [e]; exact s⟩)
    obtain ⟨v,hv⟩ := h.sound lq
    by_cases k : v = i
    · rw [k] at hv; exact Bool.noConfusion (oi.symm.trans hv)
    · rw [oe v k,off v k k] at hv; cases hv
  turn := by
    intro i j r _ hp
    obtain ⟨p,lp,off,e⟩ := hp
    by_cases n : ∃ b, Blocks M on i b (p (.inr b))
    · obtain ⟨b,s⟩ := n
      exact Or.inr ⟨b,by rw [e]; exact s⟩
    · obtain ⟨q,lq,oi,oe,same⟩ := turn_off two third h lp (fun b s => n ⟨b,s⟩)
      refine Or.inl ⟨q,lq,?_,fun b => (e b).trans (same b).symm⟩
      intro e ne _
      by_cases k : e = i
      · rw [k]; exact oi
      · rw [oe e k]; exact off e k ne

theorem every_once (n : Nat) : (every n).Nodup :=
  List.Pairwise.pmap (List.nodup_range n) _ fun _ _ _ _ ne e => ne (Fin.mk.inj e)

theorem every_length (n : Nat) : (every n).length = n := by
  unfold every; rw [List.length_pmap,List.length_range]

/-- **Two hidden bars for every three switches.** Take k switches with two positions each, k at
least three, and m hidden bars on straight tracks of any length, with any pair rules. If the
machine is exact for "at least one switch is on" then 3m is at least 2k. -/
theorem two_thirds {k m : Nat} (hk : 3 ≤ k) (M : Machine (Fin k ⊕ Fin m))
    (on : Fin k → Nat → Bool) (two : ∀ v, M.top (.inl v) ≤ 1)
    (h : Realizes M (switches (Fin m) on) Some) : 2*k ≤ 3*m := by
  have third : ∀ i j : Fin k, ∃ l, l ≠ i ∧ l ≠ j := by
    intro i j
    by_cases a : i.val ≠ 0 ∧ j.val ≠ 0
    · exact ⟨⟨0,by omega⟩,fun e => a.1 (by rw [← e]),fun e => a.2 (by rw [← e])⟩
    by_cases b : i.val ≠ 1 ∧ j.val ≠ 1
    · exact ⟨⟨1,by omega⟩,fun e => b.1 (by rw [← e]),fun e => b.2 (by rw [← e])⟩
    · refine ⟨⟨2,by omega⟩,fun e => ?_,fun e => ?_⟩
      · have : i.val = 2 := by rw [← e]
        omega
      · have : j.val = 2 := by rw [← e]
        omega
  have := (exact_frame two third h).count third (every k) (every_once k) (every m) mem_every
  rw [every_length,every_length] at this
  exact this

end PairGates
