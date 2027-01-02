-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Crown Key and its relatives: gather washers by tipping whole piles, even if some tips are missed,
and take the gathering back.

Tips on any graph of contacts. One washer lies at every site. A tip moves the whole pile of one
site onto another. A list of tips survives `k` misses if it still brings every washer home after
any `k` or fewer of its tips are left out.

* `switch_turns`: let no tip start at home and `k+1` tips start at every other site. The list
  survives `k` misses exactly when, for every `j`, the `j`-th tip at a site goes to home or to a
  site whose `j`-th tip comes later. This holds for every graph of contacts without loops.
* `least_tips`, `switch_turns_least`: on `n` sites at least `(k+1)(n-1)` tips are needed, and a
  list of that length survives exactly when it has the two properties above.
* `thick_survives`: writing every tip `k+1` times protects any list against `k` misses.

The dial. `n` bays lie in a ring and a key points at one of them. Its two wings reach `d` bays to
either side, `0 < d < n/2`. An action is a click of the key by one bay or a tip with one wing. A
program is a starting bay for the key and a list of actions. It wins if all washers and the
pointer end at home. `Dial.Reliable k` says that it wins even if up to `k` tips are missed.

* `Dial.solvable_iff`: a winning program exists exactly when `n` and `d` have no common divisor.
* `Dial.least_cost`, `Dial.paid_all`: a reliable program has at least `d(n-d)` clicks and at least
  `(k+1)(n-1)` tips. The clicks come from adding the distances of `d, 2d, 3d, ...` to the nearest
  multiple of `n`, each cut off at `d`.
* `Dial.hand_switch`, `Dial.hand_switch_price`: the two bounds are met together, there are exactly
  `2^(k+2)` shortest programs, each turns in one direction only, and half of them turn clockwise.
  With `h = k+1` this is the count `2^(h+1)` of the note.
* `Dial.one_wing`, `Dial.one_wing_only`: if the key turns only clockwise and has one wing, the
  clicks are `d(n-1)` for the clockwise wing and `(n-d)(n-1)` for the other, and there is exactly
  one shortest program.
* `Dial.fewest_actions`, `Dial.crown_key`: eight bays and span three take 22 actions, or 29 if one
  tip may be missed.

Taking it back. A `Kit` is a reversible mechanism. Every reading has one or more hidden seats, and
every action has branches that are one-to-one on the seats, with exactly one of them working at
each seat. `Kit.Returns` asks that after any program one action can be taken back to every reading
that leads to the present one.

* `Dial.undo_heights`: if the readings are the heights of the piles and the place of the key, this
  is possible exactly with at least `n+1` branches for each wing and one for each click. Further
  seats never help.
* `Dial.undo_named`: if the reading tells in which bay each named washer lies, the number is `2^n`.

Sites are counted clockwise from home. Misses are counted by `k`, where the note uses `h-1`. A
skipped tip does nothing, clicks are never skipped, and an empty pile may be tipped. Not covered:
records that keep the order of all joins, the claim `switch_catalan`, and anything about real
washers and keys. See research/puzzles/hand_switch.md.
-/

namespace HandSwitch

universe u

/-! ## Tips between sites -/

section
variable {V : Type u} [DecidableEq V]

/-- Tip the whole pile of `m.1` onto the pile of `m.2`. Piles are given by their heights. -/
def tip (m : V × V) (s : V → Nat) : V → Nat := fun v =>
  if v = m.1 then 0 else if v = m.2 then s m.2 + s m.1 else s v

/-- Carry out a list of tips, the first one first. -/
def play : List (V × V) → (V → Nat) → V → Nat
  | [], s => s
  | m :: p, s => play p (tip m s)

/-- No washer is left outside `home`. -/
def Gathered (home : V) (s : V → Nat) : Prop := ∀ v, v ≠ home → s v = 0

/-- The list still gathers one washer per site at `home` after any `k` or fewer of its tips have
been left out. -/
def Survives (home : V) (k : Nat) (p : List (V × V)) : Prop :=
  ∀ q, q.Sublist p → p.length ≤ q.length + k → Gathered home (play q (fun _ => 1))

/-- The number of tips that start at `x`. -/
def turns (x : V) (p : List (V × V)) : Nat := p.countP (fun m => decide (m.1 = x))

/-- Tip number `i` of the list (from 0) is the `j`-th tip at `x` (from 1), and it goes to `y`. -/
def Turn (p : List (V × V)) (j : Nat) (x : V) (i : Nat) (y : V) : Prop :=
  p[i]? = some (x,y) ∧ turns x (p.take (i+1)) = j

/-- Where a washer ends that starts at `v`. -/
def follow : List (V × V) → V → V
  | [], v => v
  | m :: p, v => follow p (if v = m.1 then m.2 else v)

theorem play_pos (p : List (V × V)) (s : V → Nat) (no : ∀ m ∈ p, m.1 ≠ m.2) (v : V) :
    0 < play p s v ↔ ∃ w, 0 < s w ∧ follow p w = v := by
  induction p generalizing s with
  | nil => simp [play,follow]
  | cons m p ih =>
    have ne := no m (by simp)
    rw [play,ih _ (fun m h => no m (by simp [h]))]
    constructor
    · intro ⟨w,pos,e⟩
      by_cases a : w = m.1
      · simp [tip,a] at pos
      · by_cases b : w = m.2
        · subst b
          simp only [tip,a,if_false,if_true] at pos
          by_cases c : 0 < s m.2
          · exact ⟨m.2,c,by simp [follow,a,e]⟩
          · exact ⟨m.1,by omega,by simp [follow,e]⟩
        · simp only [tip,a,b,if_false] at pos
          exact ⟨w,pos,by simp [follow,a,e]⟩
    · intro ⟨w,pos,e⟩
      by_cases a : w = m.1
      · subst a
        refine ⟨m.2,?_,by simpa [follow] using e⟩
        simp only [tip,ne.symm,if_false,if_true]; omega
      · refine ⟨w,?_,by simpa [follow,a] using e⟩
        simp only [tip,a,if_false]
        split
        · next b => subst b; omega
        · exact pos

theorem gathered_iff {home : V} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2) :
    Gathered home (play p (fun _ => 1)) ↔ ∀ v, follow p v = home := by
  constructor
  · intro g v
    apply Classical.byContradiction
    intro ne
    have := (play_pos p (fun _ => 1) no _).2 ⟨v,by decide,rfl⟩
    have := g _ ne
    omega
  · intro f v ne
    apply Classical.byContradiction
    intro z
    have ⟨w,_,e⟩ := (play_pos p (fun _ => 1) no v).1 (by omega)
    exact ne (e ▸ f w)

theorem follow_append (p q : List (V × V)) (v : V) : follow (p ++ q) v = follow q (follow p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- A washer stays where it is if no tip starts there. -/
theorem follow_stay {p : List (V × V)} {v : V} (h : ∀ m ∈ p, m.1 ≠ v) : follow p v = v := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have := (h m (by simp)).symm
    simp only [follow,this,if_false]
    exact ih fun m hm => h m (by simp [hm])

/-! ## The test read from the end of the list -/

/-- Every tip starts outside `home`, and it goes to `home` or to a site that has more tips left. -/
def Layered (home : V) : List (V × V) → Prop
  | [] => True
  | m :: p => m.1 ≠ home ∧ (m.2 = home ∨ turns m.1 p < turns m.2 p) ∧ Layered home p

theorem turns_cons (x : V) (m : V × V) (p : List (V × V)) :
    turns x (m :: p) = turns x p + if m.1 = x then 1 else 0 := by
  simp [turns,List.countP_cons]

theorem turns_append (x : V) (p q : List (V × V)) :
    turns x (p ++ q) = turns x p + turns x q := by simp [turns]

theorem layered_home {home : V} {p q : List (V × V)} (s : q.Sublist p) (L : Layered home p) :
    ∀ v, (v = home ∨ p.length < q.length + turns v p) → follow q v = home := by
  induction s with
  | slnil => intro v h; simpa [turns,follow] using h
  | @cons q p m _ ih =>
    intro v h
    apply ih L.2.2
    rw [turns_cons,List.length_cons] at h
    exact h.imp_right fun h => by split at h <;> omega
  | @cons₂ q p m _ ih =>
    intro v h
    rw [turns_cons,List.length_cons,List.length_cons] at h
    have ⟨a,b,c⟩ := L
    rw [follow]
    apply ih c
    split
    · next e =>
      subst e
      have h := h.resolve_left a
      rcases b with b | b
      · exact .inl b
      · simp at h; omega
    · next e =>
      have : ¬ m.1 = v := fun h => e h.symm
      simp only [this,if_false] at h
      exact h.imp_right fun h => by omega

/-- The list with all tips from `x` taken out. -/
def without (x : V) (p : List (V × V)) : List (V × V) := p.filter (fun m => !decide (m.1 = x))

theorem without_length (x : V) (p : List (V × V)) :
    (without x p).length + turns x p = p.length := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [turns_cons]
    by_cases h : m.1 = x <;> simp [without,h] <;> simp [without] at ih <;> omega

theorem without_ne {x : V} {p : List (V × V)} : ∀ m ∈ without x p, m.1 ≠ x := by
  intro m h; simpa using (List.mem_filter.1 h).2

theorem survives_step {home x y : V} {k : Nat} {A B : List (V × V)}
    (no : ∀ m ∈ A ++ (x,y) :: B, m.1 ≠ m.2) (S : Survives home k (A ++ (x,y) :: B))
    (hk : turns x A + turns x B ≤ k) : y = home ∨ turns x B < turns y B := by
  apply Classical.byContradiction
  intro h
  have sub : (without x A ++ (x,y) :: without y B).Sublist (A ++ (x,y) :: B) :=
    (List.filter_sublist A).append ((List.filter_sublist B).cons₂ _)
  have a := without_length x A
  have b := without_length y B
  have g := S _ sub (by simp only [List.length_append,List.length_cons]; omega)
  rw [gathered_iff fun m hm => no m (sub.subset hm)] at g
  have g := g x
  rw [follow_append,follow_stay without_ne,follow,if_pos rfl,follow_stay without_ne] at g
  exact h (.inl g)

theorem layered_iff {home : V} {k : Nat} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2)
    (zero : turns home p = 0) (tight : ∀ x, x ≠ home → turns x p = k+1) :
    Survives home k p ↔ Layered home p := by
  constructor
  · intro S
    suffices ∀ B A, p = A ++ B → Layered home B from this p [] rfl
    intro B
    induction B with
    | nil => intros; trivial
    | cons m B ih =>
      intro A e
      have ne : m.1 ≠ home := by
        intro h
        rw [e,turns_append,turns_cons,if_pos h] at zero
        omega
      refine ⟨ne,?_,ih (A ++ [m]) (by simp [e])⟩
      have t := tight _ ne
      rw [e,turns_append,turns_cons,if_pos rfl] at t
      subst e
      exact survives_step no S (by omega)
  · intro L q s len
    rw [gathered_iff fun m hm => no m (s.subset hm)]
    intro v
    apply layered_home s L
    by_cases h : v = home
    · exact .inl h
    · right; rw [tight v h]; omega

omit [DecidableEq V] in
theorem turn_split {p : List (V × V)} {i : Nat} {m : V × V} (h : p[i]? = some m) :
    p = p.take i ++ m :: p.drop (i+1) ∧ p.take (i+1) = p.take i ++ [m] := by
  have ⟨lt,e⟩ := List.getElem?_eq_some.1 h
  subst e
  exact ⟨by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop],
    by rw [List.take_succ,List.getElem?_eq_getElem lt]; rfl⟩

/-- Somewhere in the list stands the `j`-th tip at `x`, if there are that many. -/
theorem turn_exists {p : List (V × V)} {x : V} {j : Nat} (pos : 0 < j) (le : j ≤ turns x p) :
    ∃ i z, Turn p j x i z := by
  induction p generalizing j with
  | nil => simp [turns] at le; omega
  | cons m p ih =>
    rw [turns_cons] at le
    by_cases e : m.1 = x
    · rw [if_pos e] at le
      by_cases one : j = 1
      · refine ⟨0,m.2,by simp [← e],?_⟩
        simp [turns_cons,turns,e,one]
      · obtain ⟨i,z,a,b⟩ := ih (j := j-1) (by omega) (by omega)
        refine ⟨i+1,z,by simpa using a,?_⟩
        rw [List.take_succ_cons,turns_cons,if_pos e,b]; omega
    · rw [if_neg e] at le
      obtain ⟨i,z,a,b⟩ := ih pos le
      refine ⟨i+1,z,by simpa using a,?_⟩
      rw [List.take_succ_cons,turns_cons,if_neg e,b]; rfl

theorem layered_turns {home : V} {k : Nat} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2)
    (zero : turns home p = 0) (tight : ∀ x, x ≠ home → turns x p = k+1) :
    Layered home p ↔
      ∀ j x i y, Turn p j x i y → y = home ∨ ∃ i' z, i < i' ∧ Turn p j y i' z := by
  have count : ∀ {A x y B}, p = A ++ (x,y) :: B → x ≠ home ∧ x ≠ y ∧
      turns x A + turns x B = k ∧ (y ≠ home → turns y A + turns y B = k+1) := by
    intro A x y B e
    have ne := no (x,y) (by simp [e])
    have hx : x ≠ home := by
      intro h
      rw [e,turns_append,turns_cons,if_pos h] at zero; omega
    have tx := tight x hx
    rw [e,turns_append,turns_cons,if_pos rfl] at tx
    refine ⟨hx,ne,by omega,fun hy => ?_⟩
    have ty := tight y hy
    rw [e,turns_append,turns_cons,if_neg ne] at ty
    exact ty
  constructor
  · intro L j x i y ⟨a,b⟩
    have ⟨e,t⟩ := turn_split a
    have ⟨hx,ne,cx,cy⟩ := count e
    have L' : ∀ A B, Layered home (A ++ B) → Layered home B := by
      intro A
      induction A with
      | nil => intro B h; exact h
      | cons m A ih => intro B h; exact ih B h.2.2
    rw [e] at L
    have l := (L' _ _ L).2.1
    rw [t,turns_append,turns_cons,if_pos rfl] at b
    simp only [turns,List.countP_nil] at b
    change turns x _ + _ = j at b
    by_cases hy : y = home
    · exact .inl hy
    · right
      have l := l.resolve_left hy
      have cy := cy hy
      simp only at l
      obtain ⟨i',z,c,f⟩ := turn_exists (p := p.drop (i+1)) (x := y) (j := j - turns y (p.take i))
        (by omega) (by omega)
      refine ⟨i+1+i',z,by omega,?_,?_⟩
      · rw [← c,List.getElem?_drop]
      · rw [Nat.add_assoc,List.take_add,turns_append,f,t,turns_append,turns_cons,if_neg ne]
        simp only [turns,List.countP_nil]
        change turns y _ + _ + (_ - turns y _) = j
        omega
  · intro C
    suffices ∀ B A, p = A ++ B → Layered home B from this p [] rfl
    intro B
    induction B with
    | nil => intros; trivial
    | cons m B ih =>
      intro A e
      obtain ⟨x,y⟩ := m
      have ⟨hx,ne,cx,cy⟩ := count e
      refine ⟨hx,?_,ih (A ++ [(x,y)]) (by simp [e])⟩
      have here : p[A.length]? = some (x,y) := by
        rw [e,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; simp
      have ⟨_,t⟩ := turn_split here
      rcases C _ x A.length y ⟨here,rfl⟩ with h | ⟨i',z,lt,c,f⟩
      · exact .inl h
      · by_cases hy : y = home
        · exact .inl hy
        · right
          have cy := cy hy
          have ⟨_,t'⟩ := turn_split c
          have sub : (p.take (A.length+1)).Sublist (p.take i') := by
            have : p.take (A.length+1) = (p.take i').take (A.length+1) := by
              rw [List.take_take]; congr 1; omega
            rw [this]; exact List.take_sublist _ _
          have le := sub.countP_le (p := fun m => decide (m.1 = y))
          change turns y _ ≤ turns y _ at le
          have pre : p.take A.length = A := by rw [e]; simp
          rw [t'] at f
          rw [t,pre] at f le
          simp only [turns_append,turns_cons,if_neg ne,if_true] at f le
          simp only [turns,List.countP_nil] at f le
          change turns y _ + _ = turns x _ + _ at f
          change turns y _ + _ ≤ turns y _ at le
          show turns x B < turns y B
          omega

/-- **The omission test.** -/
theorem switch_turns {G : V → V → Prop} (loopless : ∀ x, ¬ G x x) {home : V} {k : Nat}
    {p : List (V × V)} (legal : ∀ m ∈ p, G m.1 m.2)
    (zero : turns home p = 0) (tight : ∀ x, x ≠ home → turns x p = k+1) :
    Survives home k p ↔
      ∀ j x i y, Turn p j x i y → y = home ∨ ∃ i' z, i < i' ∧ Turn p j y i' z := by
  have no : ∀ m ∈ p, m.1 ≠ m.2 := fun m h e => loopless m.1 (by have := legal m h; rwa [← e] at this)
  exact (layered_iff no zero tight).trans (layered_turns no zero tight)

/-! ## The fewest tips -/

/-- A list that survives `k` misses has at least `k+1` tips at every site outside `home`. -/
theorem least_turns {home : V} {k : Nat} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2)
    (S : Survives home k p) : ∀ x, x ≠ home → k+1 ≤ turns x p := by
  intro x hx
  apply Classical.byContradiction
  intro lt
  have a := without_length x p
  have g := S _ (List.filter_sublist p) (show _ ≤ (without x p).length + k by omega)
  rw [gathered_iff fun m hm => no m (List.mem_filter.1 hm).1] at g
  have g := g x
  rw [follow_stay (p := p.filter _) fun m hm => without_ne (p := p) m hm] at g
  exact hx g

/-- The sum of `f` over a list. -/
def sum {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sum f l

theorem sum_add {α : Type u} (f g : α → Nat) (l : List α) :
    sum (fun a => f a + g a) l = sum f l + sum g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum,ih]; omega

theorem sum_zero {α : Type u} {f : α → Nat} {l : List α} (h : ∀ a ∈ l, f a = 0) : sum f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sum,h a (by simp),ih fun b hb => h b (by simp [hb])]

theorem sum_one {sites : List V} (nodup : sites.Nodup) {x : V} (h : x ∈ sites) (c : Nat) :
    sum (fun v => if x = v then c else 0) sites = c := by
  induction sites with
  | nil => simp at h
  | cons a l ih =>
    have ⟨n,nodup⟩ := List.nodup_cons.1 nodup
    rw [sum]
    by_cases e : x = a
    · subst e
      have z : sum (fun v => if x = v then c else 0) l = 0 :=
        sum_zero fun b hb => if_neg fun (e : x = b) => n (e ▸ hb)
      rw [if_pos rfl,z]; rfl
    · rw [if_neg e,ih nodup ((List.mem_cons.1 h).resolve_left e)]; omega

theorem sum_turns {sites : List V} (nodup : sites.Nodup) (all : ∀ v, v ∈ sites)
    (p : List (V × V)) : sum (fun v => turns v p) sites = p.length := by
  induction p with
  | nil => exact sum_zero fun _ _ => rfl
  | cons m p ih =>
    have : (fun v => turns v (m :: p)) = fun v => turns v p + if m.1 = v then 1 else 0 :=
      funext fun v => turns_cons v m p
    rw [this,sum_add,ih,sum_one nodup (all _) 1]; rfl

theorem sum_least {home : V} {f : V → Nat} {k : Nat} (least : ∀ x, x ≠ home → k+1 ≤ f x) :
    ∀ {sites : List V}, sites.Nodup →
      (k+1)*sites.length ≤ sum f sites + (if home ∈ sites then k+1 else 0) ∧
      ((k+1)*sites.length = sum f sites + (if home ∈ sites then k+1 else 0) →
        ∀ x ∈ sites, f x = if x = home then 0 else k+1) := by
  intro sites nodup
  induction sites with
  | nil => simp [sum]
  | cons a l ih =>
    have ⟨n,nodup⟩ := List.nodup_cons.1 nodup
    have ⟨i,j⟩ := ih nodup
    rw [sum,List.length_cons,Nat.mul_succ]
    by_cases e : a = home
    · subst e
      rw [if_neg n] at i j
      rw [if_pos (by simp)]
      refine ⟨by omega,fun h x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [if_pos rfl]; omega
      · exact j (by omega) x hx
    · have m : (home ∈ a :: l) = (home ∈ l) := by
        rw [List.mem_cons]; exact propext ⟨fun h => h.resolve_left (Ne.symm e),.inr⟩
      have la := least a e
      simp only [m]
      refine ⟨by omega,fun h x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [if_neg e]; omega
      · exact j (by omega) x hx

/-- On `n` sites a list that survives `k` misses has at least `(k+1)(n-1)` tips. With exactly so
many, no tip starts at home and `k+1` tips start at every other site. -/
theorem least_tips {sites : List V} (nodup : sites.Nodup) (all : ∀ v, v ∈ sites) {home : V}
    {k : Nat} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2) (S : Survives home k p) :
    (k+1)*(sites.length-1) ≤ p.length ∧
      (p.length = (k+1)*(sites.length-1) →
        turns home p = 0 ∧ ∀ x, x ≠ home → turns x p = k+1) := by
  have ⟨a,b⟩ := sum_least (least_turns no S) nodup
  rw [sum_turns nodup all,if_pos (all _)] at a b
  have pos : 0 < sites.length := List.length_pos_of_mem (all home)
  have : (k+1)*sites.length = (k+1)*(sites.length-1) + (k+1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨by omega,fun e => ?_⟩
  have b := b (by omega)
  exact ⟨by simpa using b home (all _),fun x hx => by simpa [hx] using b x (all _)⟩

/-- **The omission test for the shortest lists.** With `n` sites and exactly `(k+1)(n-1)` tips,
fewer than which never suffice, a list survives `k` misses exactly when no tip starts at home,
`k+1` tips start at every other site, and the `j`-th tip at a site goes to home or to a site whose
`j`-th tip comes later. -/
theorem switch_turns_least {G : V → V → Prop} (loopless : ∀ x, ¬ G x x) {sites : List V}
    (nodup : sites.Nodup) (all : ∀ v, v ∈ sites) {home : V} {k : Nat} {p : List (V × V)}
    (legal : ∀ m ∈ p, G m.1 m.2) (len : p.length = (k+1)*(sites.length-1)) :
    Survives home k p ↔ (turns home p = 0 ∧ ∀ x, x ≠ home → turns x p = k+1) ∧
      ∀ j x i y, Turn p j x i y → y = home ∨ ∃ i' z, i < i' ∧ Turn p j y i' z := by
  have no : ∀ m ∈ p, m.1 ≠ m.2 := fun m h e => loopless m.1 (by have := legal m h; rwa [← e] at this)
  constructor
  · intro S
    have t := (least_tips nodup all no S).2 len
    exact ⟨t,(switch_turns loopless legal t.1 t.2).1 S⟩
  · intro ⟨t,C⟩
    exact (switch_turns loopless legal t.1 t.2).2 C

/-- Every tip written `k+1` times. -/
def thick (k : Nat) : List (V × V) → List (V × V)
  | [] => []
  | m :: p => List.replicate (k+1) m ++ thick k p

theorem follow_thick {k : Nat} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2) :
    ∀ {q}, q.Sublist (thick k p) → (thick k p).length ≤ q.length + k →
      ∀ v, follow q v = follow p v := by
  induction p with
  | nil => intro q s _ v; rw [thick,List.sublist_nil] at s; rw [s]
  | cons m p ih =>
    intro q s len v
    obtain ⟨a,b,rfl,sa,sb⟩ := List.sublist_append_iff.1 s
    obtain ⟨n,le,rfl⟩ := List.sublist_replicate_iff.1 sa
    have lb := sb.length_le
    simp only [thick,List.length_append,List.length_replicate] at len
    have ne := no m (by simp)
    have step : ∀ n v, 0 < n → follow (List.replicate n m) v = if v = m.1 then m.2 else v := by
      intro n
      induction n with
      | zero => intro _ h; omega
      | succ n jh =>
        intro v _
        rw [List.replicate_succ,follow]
        by_cases z : n = 0
        · subst z; rfl
        · rw [jh _ (by omega)]
          split
          · rw [if_neg ne.symm]
          · rfl
    rw [follow_append,step _ _ (by omega),ih (fun m h => no m (by simp [h])) sb (by omega)]
    rfl

/-- Writing every tip `k+1` times protects any list against `k` misses. -/
theorem thick_survives {home : V} {k : Nat} {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2)
    (S : Survives home 0 p) : Survives home k (thick k p) := by
  have no' : ∀ m ∈ thick k p, m.1 ≠ m.2 := by
    clear S
    induction p with
    | nil => simp [thick]
    | cons m p ih =>
      intro a h
      rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; exact no m (by simp)
      · exact ih (fun m h => no m (by simp [h])) a h
  intro q s len
  rw [gathered_iff fun m h => no' m (s.subset h)]
  intro v
  rw [follow_thick no s len]
  exact (gathered_iff no).1 (S p (List.Sublist.refl _) (by omega)) v

theorem sum_tip {sites : List V} (nodup : sites.Nodup) (all : ∀ v, v ∈ sites) {m : V × V}
    (ne : m.1 ≠ m.2) (s : V → Nat) : sum (tip m s) sites = sum s sites := by
  have a := sum_add (tip m s) (fun v => if m.1 = v then s m.1 else 0) sites
  have b := sum_add s (fun v => if m.2 = v then s m.1 else 0) sites
  rw [sum_one nodup (all _)] at a b
  have : (fun v => tip m s v + if m.1 = v then s m.1 else 0) =
      fun v => s v + if m.2 = v then s m.1 else 0 := by
    funext v
    unfold tip
    by_cases h : v = m.1
    · subst h; simp [ne.symm]
    · by_cases h' : v = m.2
      · subst h'; simp [ne,ne.symm]
      · simp [h,h',Ne.symm h,Ne.symm h']
  rw [this] at a
  omega

/-- No washer is lost: if nothing is left outside `home`, all washers lie at `home`. -/
theorem tower {sites : List V} (nodup : sites.Nodup) (all : ∀ v, v ∈ sites) {home : V}
    {p : List (V × V)} (no : ∀ m ∈ p, m.1 ≠ m.2) (g : Gathered home (play p (fun _ => 1))) :
    play p (fun _ => 1) home = sites.length := by
  have kept : ∀ s, sum (play p s) sites = sum s sites := by
    clear g
    induction p with
    | nil => intro s; rfl
    | cons m p ih =>
      intro s
      rw [play,ih (fun m h => no m (by simp [h])),sum_tip nodup all (no m (by simp))]
  have ones : ∀ l : List V, sum (fun _ => 1) l = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [sum,ih,List.length_cons]; omega
  have alone : play p (fun _ => 1) =
      fun v => if home = v then play p (fun _ => 1) home else 0 := by
    funext v; split
    · next h => rw [h]
    · next h => exact g v (Ne.symm h)
  have k := kept (fun _ => 1)
  rw [alone,sum_one nodup (all _),ones] at k
  exact k

end

/-! ## The dial and its programs -/

/-- `n` bays in a ring and a key whose two wings reach `d` bays to either side, `0 < d < n/2`. -/
structure Dial where
  n : Nat
  d : Nat
  pos : 0 < d
  room : 2*d < n

inductive Wing | L | R deriving DecidableEq, Repr

/-- One click clockwise, one click anticlockwise, or a tip with one of the wings. -/
inductive Act | cw | ccw | tip (w : Wing) deriving DecidableEq, Repr

/-- What lies on the table: the bay under the long pointer and the height of every pile. -/
structure Table (n : Nat) where
  aim : Fin n
  piles : Fin n → Nat

namespace Dial
variable (D : Dial)

/-- Bay `x`, counted clockwise from home around the ring. -/
def site (x : Int) : Fin D.n :=
  ⟨(x % (D.n : Int)).toNat,by
    have := D.room
    have a := Int.emod_nonneg x (b := D.n) (by omega)
    have b := Int.emod_lt_of_pos x (b := D.n) (by omega)
    have c := Int.toNat_of_nonneg a
    omega⟩

/-- The home bay. -/
def home : Fin D.n := D.site 0

/-- How far a wing reaches, clockwise. -/
def reach : Wing → Int
  | .L => -D.d
  | .R => D.d

/-- The bay under a wing. -/
def under (w : Wing) (p : Fin D.n) : Fin D.n := D.site (p.val + D.reach w)

/-- What one action does. A tip moves the whole pile under the long pointer. -/
def act : Act → Table D.n → Table D.n
  | .cw, t => ⟨D.site (t.aim.val + 1),t.piles⟩
  | .ccw, t => ⟨D.site (t.aim.val - 1),t.piles⟩
  | .tip w, t => ⟨t.aim,tip (t.aim,D.under w t.aim) t.piles⟩

/-- Play a program, the first action first. -/
def run : List Act → Table D.n → Table D.n
  | [], t => t
  | a :: s, t => run s (D.act a t)

/-- All `n` washers lie at home and the pointer shows home. -/
def Won (t : Table D.n) : Prop := t.aim = D.home ∧ ∀ v, t.piles v = if v = D.home then D.n else 0

end Dial

/-- `Skip k s t`: a friend plays the program `s` but leaves out exactly `k` tips, and `t` is what
is really played. -/
inductive Skip : Nat → List Act → List Act → Prop where
  | done : Skip 0 [] []
  | keep (a) {k s t} : Skip k s t → Skip k (a :: s) (a :: t)
  | miss (w) {k s t} : Skip k s t → Skip (k+1) (.tip w :: s) t

/-- From one washer in every bay and the pointer at `start`, the program wins even if up to `k` of
its tips are left out. -/
def Dial.Reliable (D : Dial) (k : Nat) (start : Fin D.n) (s : List Act) : Prop :=
  ∀ j t, j ≤ k → Skip j s t → D.Won (D.run t ⟨start,fun _ => 1⟩)

def isTip : Act → Bool
  | .tip _ => true
  | _ => false

/-- The number of tips of a program. -/
def tipCount (s : List Act) : Nat := s.countP isTip

/-- The number of clicks of a program. -/
def clickCount (s : List Act) : Nat := s.countP (fun a => !isTip a)

theorem clicks_tips (s : List Act) : clickCount s + tipCount s = s.length := by
  rw [List.length_eq_countP_add_countP isTip (l := s),Nat.add_comm,tipCount,clickCount]
  congr 2; funext a; cases a <;> rfl

/-! ## Bays -/

namespace Dial
variable {D : Dial}

theorem npos (D : Dial) : 0 < D.n := by have := D.room; omega

theorem site_eq {x y : Int} : D.site x = D.site y ↔ (D.n : Int) ∣ x - y := by
  have := D.npos
  have a := Int.emod_nonneg x (b := D.n) (by omega)
  have b := Int.emod_nonneg y (b := D.n) (by omega)
  rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  unfold site
  rw [Fin.mk.injEq]
  have c := Int.toNat_of_nonneg a
  have e := Int.toNat_of_nonneg b
  omega

theorem site_shift {x y : Int} (k : Int) (h : x = y + D.n * k) : D.site x = D.site y :=
  site_eq.2 ⟨k,by omega⟩

theorem site_val (p : Fin D.n) : D.site p.val = p := by
  apply Fin.ext
  show ((p.val : Int) % (D.n : Int)).toNat = p.val
  rw [Int.emod_eq_of_lt (by omega) (by have := p.isLt; omega)]; rfl

theorem site_add (x c : Int) : D.site ((D.site x).val + c) = D.site (x + c) := by
  rw [site_eq]
  have h : D.site (D.site x).val = D.site x := site_val _
  rw [site_eq] at h
  have : ((D.site x).val : Int) + c - (x + c) = (D.site x).val - x := by omega
  rwa [this]

theorem site_cases (p : Fin D.n) : ∃ x : Int, p = D.site x := ⟨_,(site_val p).symm⟩

theorem reach_not_dvd (w : Wing) : ¬ (D.n : Int) ∣ D.reach w := by
  have := D.room; have := D.pos
  intro ⟨k,h⟩
  have hk : k = 0 := by
    apply Classical.byContradiction
    intro ne
    have : (D.n : Int) * 1 ≤ D.n * k ∨ (D.n : Int) * k ≤ D.n * (-1) := by
      by_cases s : 0 < k
      · exact .inl (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
      · exact .inr (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
    cases w <;> simp only [reach] at h <;> omega
  subst hk
  cases w <;> simp only [reach] at h <;> omega

theorem under_ne (w : Wing) (p : Fin D.n) : p ≠ D.under w p := by
  obtain ⟨x,rfl⟩ := site_cases p
  rw [under,site_add]
  intro h
  have h := site_eq.1 h.symm
  have : x + D.reach w - x = D.reach w := by omega
  rw [this] at h
  exact reach_not_dvd w h

/-- All bays, each once. -/
def bays (D : Dial) : List (Fin D.n) := (List.range D.n).map (fun i : Nat => D.site i)

theorem map_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, n, h => by
    have ⟨x,y⟩ := List.nodup_cons.1 n
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,map_nodup y fun a ha b hb => h a (by simp [ha]) b (by simp [hb])⟩
    intro m
    obtain ⟨b,hb,e⟩ := List.mem_map.1 m
    exact x (h b (by simp [hb]) a (by simp) e ▸ hb)

theorem bays_all (v : Fin D.n) : v ∈ D.bays :=
  List.mem_map.2 ⟨v.val,List.mem_range.2 v.isLt,site_val v⟩

theorem site_small {i : Nat} (h : i < D.n) : (D.site i).val = i := by
  have := congrArg Fin.val (site_val (D := D) ⟨i,h⟩)
  exact this

theorem bays_nodup : D.bays.Nodup := by
  apply map_nodup (List.nodup_range _)
  intro a ha b hb h
  rw [← site_small (D := D) (List.mem_range.1 ha),← site_small (D := D) (List.mem_range.1 hb),h]

theorem bays_length : D.bays.length = D.n := by simp [bays]

/-! ## From programs to lists of tips -/

/-- Where the pointer stands after a program. -/
def endAim (D : Dial) : Fin D.n → List Act → Fin D.n
  | p, [] => p
  | p, .cw :: s => D.endAim (D.site (p.val + 1)) s
  | p, .ccw :: s => D.endAim (D.site (p.val - 1)) s
  | p, .tip _ :: s => D.endAim p s

/-- The tips of a program as pairs of bays. -/
def trail (D : Dial) : Fin D.n → List Act → List (Fin D.n × Fin D.n)
  | _, [] => []
  | p, .cw :: s => D.trail (D.site (p.val + 1)) s
  | p, .ccw :: s => D.trail (D.site (p.val - 1)) s
  | p, .tip w :: s => (p,D.under w p) :: D.trail p s

theorem run_eq (s : List Act) : ∀ t : Table D.n,
    D.run s t = ⟨D.endAim t.aim s,play (D.trail t.aim s) t.piles⟩ := by
  induction s with
  | nil => intro t; rfl
  | cons a s ih => intro t; rw [run,ih]; cases a <;> rfl

theorem trail_no (s : List Act) : ∀ p, ∀ m ∈ D.trail p s, m.1 ≠ m.2 := by
  induction s with
  | nil => intro p m h; simp [trail] at h
  | cons a s ih =>
    intro p m h
    cases a with
    | cw => exact ih _ m h
    | ccw => exact ih _ m h
    | tip w =>
      rcases List.mem_cons.1 h with rfl | h
      · exact under_ne w p
      · exact ih _ m h

theorem trail_length (s : List Act) : ∀ p, (D.trail p s).length = tipCount s := by
  induction s with
  | nil => intro p; rfl
  | cons a s ih =>
    intro p
    cases a <;> simp [trail,ih,tipCount,isTip]

theorem skip_trail {k s t} (h : Skip k s t) : ∀ p, D.endAim p t = D.endAim p s ∧
    (D.trail p t).Sublist (D.trail p s) ∧ (D.trail p s).length = (D.trail p t).length + k := by
  induction h with
  | done => intro p; exact ⟨rfl,List.Sublist.refl _,rfl⟩
  | keep a _ ih =>
    intro p
    cases a with
    | cw => exact ih _
    | ccw => exact ih _
    | tip w =>
      have ⟨x,y,z⟩ := ih p
      refine ⟨x,y.cons₂ _,?_⟩
      simp only [trail,List.length_cons,z]; omega
  | miss w _ ih =>
    intro p
    have ⟨x,y,z⟩ := ih p
    refine ⟨x,y.cons _,?_⟩
    simp only [trail,List.length_cons,z]; omega

theorem trail_skip (s : List Act) : ∀ p q, q.Sublist (D.trail p s) →
    ∃ k t, Skip k s t ∧ D.trail p t = q := by
  induction s with
  | nil => intro p q h; exact ⟨0,[],.done,(List.sublist_nil.1 h).symm⟩
  | cons a s ih =>
    intro p q h
    cases a with
    | cw => have ⟨k,t,x,y⟩ := ih _ q h; exact ⟨k,.cw :: t,.keep _ x,y⟩
    | ccw => have ⟨k,t,x,y⟩ := ih _ q h; exact ⟨k,.ccw :: t,.keep _ x,y⟩
    | tip w =>
      rcases List.sublist_cons_iff.1 h with h | ⟨r,rfl,_⟩
      · have ⟨k,t,x,y⟩ := ih _ q h; exact ⟨k+1,t,.miss w x,y⟩
      · have ⟨k,t,x,y⟩ := ih p r (List.cons_sublist_cons.1 h)
        exact ⟨k,.tip w :: t,.keep _ x,by rw [trail,y]⟩

/-- Reliable programs are those that bring the pointer home and whose tips survive. -/
theorem reliable_iff {k : Nat} {p : Fin D.n} {s : List Act} :
    D.Reliable k p s ↔ D.endAim p s = D.home ∧ Survives D.home k (D.trail p s) := by
  constructor
  · intro R
    constructor
    · have all : ∀ s, Skip 0 s s := by
        intro s; induction s with
        | nil => exact .done
        | cons a s ih => exact .keep a ih
      have := (R 0 s (by omega) (all s)).1
      rwa [run_eq] at this
    · intro q sub len
      obtain ⟨j,t,x,y⟩ := trail_skip s p q sub
      have ⟨_,_,l⟩ := skip_trail (D := D) x p
      rw [y] at l
      have w := (R j t (by omega) x).2
      rw [run_eq] at w
      intro v hv
      have := w v
      rw [if_neg hv] at this
      simpa only [y] using this
  · intro ⟨e,S⟩ j t le x
    have ⟨a,b,c⟩ := skip_trail (D := D) x p
    rw [run_eq]
    have g := S _ b (by omega)
    refine ⟨a.trans e,fun v => ?_⟩
    by_cases h : v = D.home
    · rw [if_pos h,h]
      exact (tower bays_nodup bays_all (trail_no t p) g).trans bays_length
    · rw [if_neg h]; exact g v h

end Dial

/-! ## Lists without repetition -/

local instance : BEq Nat := instBEqOfDecidableEq

/-- A list of different numbers below `n` has at most `n` entries. With `n` entries it has all of
them, and sums over it are sums over all numbers below `n`. -/
theorem full_list (f : Nat → Nat) : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) →
    l.length ≤ n ∧ (l.length = n → (∀ x, x < n → x ∈ l) ∧ sum f l = sum f (List.range n))
  | 0, l, _, h => by
    cases l with
    | nil => exact ⟨Nat.le_refl _,fun _ => ⟨fun _ h => by omega,rfl⟩⟩
    | cons a l => have := h a (by simp); omega
  | n+1, l, nd, h => by
    have split : sum f (List.range (n+1)) = f n + sum f (List.range n) := by
      rw [List.range_succ]
      generalize List.range n = r
      induction r with
      | nil => rfl
      | cons a r ih => rw [List.cons_append,sum,ih,sum]; omega
    by_cases m : n ∈ l
    · have ⟨a,b⟩ := full_list f n (l.erase n) (nd.erase n) (by
        intro x hx
        have ⟨p,q⟩ := (List.Nodup.mem_erase_iff nd).1 hx
        have := h x q; omega)
      have len := List.length_erase_of_mem m
      have pos := List.length_pos_of_mem m
      refine ⟨by omega,fun e => ?_⟩
      have ⟨b,c⟩ := b (by omega)
      constructor
      · intro x hx
        by_cases e : x = n
        · exact e ▸ m
        · exact List.mem_of_mem_erase (b x (by omega))
      · have : sum f l = f n + sum f (l.erase n) := by
          have p := List.perm_cons_erase m
          have inv : ∀ {a b : List Nat}, a.Perm b → sum f a = sum f b := by
            intro a b p
            induction p with
            | nil => rfl
            | cons _ _ ih => simp only [sum,ih]
            | swap => simp only [sum]; omega
            | trans _ _ h k => exact h.trans k
          exact inv p
        rw [this,c,split]
    · have ⟨a,_⟩ := full_list f n l nd (by
        intro x hx
        have := h x hx
        have : x ≠ n := fun e => m (e ▸ hx)
        omega)
      exact ⟨by omega,fun e => by omega⟩

/-- There is no one-to-one map from `m` numbers into fewer. -/
theorem count_le {m b : Nat} (f : Nat → Nat) (into : ∀ i, i < m → f i < b)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ b := by
  have := (full_list (fun _ => 0) b ((List.range m).map f)
    (Dial.map_nodup (List.nodup_range m) fun i hi j hj =>
      inj i j (List.mem_range.1 hi) (List.mem_range.1 hj)) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hx
      exact into i (List.mem_range.1 hi))).1
  simpa using this

namespace Dial
variable {D : Dial}

/-- On a coprime ring different multiples of the span below `n` are different bays. -/
theorem span_inj (co : Nat.gcd D.n D.d = 1) {i j : Nat} (hi : i < D.n) (hj : j < D.n)
    (h : D.site (i*D.d : Nat) = D.site (j*D.d : Nat)) : i = j := by
  have key : ∀ {i j : Nat}, i ≤ j → j < D.n → (D.n : Int) ∣ (i*D.d : Nat) - (j*D.d : Nat) →
      i = j := by
    intro i j le hj h
    have e : ((i*D.d : Nat) : Int) - (j*D.d : Nat) = -((j-i)*D.d : Nat) := by
      have : i*D.d ≤ j*D.d := Nat.mul_le_mul_right _ le
      rw [Nat.mul_sub_right_distrib]; omega
    rw [e,Int.dvd_neg,Int.ofNat_dvd] at h
    have h := Nat.dvd_gcd (Nat.dvd_mul_left D.n (j-i)) h
    rw [Nat.gcd_mul_left,co,Nat.mul_one] at h
    rcases Nat.eq_zero_or_pos (j-i) with z | z
    · omega
    · have := Nat.le_of_dvd z h; omega
  have h := site_eq.1 h
  rcases Nat.le_total i j with le | le
  · exact key le hj h
  · refine (key le hi ?_).symm
    have := Int.dvd_neg.2 h
    rwa [Int.neg_sub] at this

/-- On a coprime ring every bay is a multiple of the span. -/
theorem span_all (co : Nat.gcd D.n D.d = 1) (v : Fin D.n) :
    ∃ i, i < D.n ∧ v = D.site (i*D.d : Nat) := by
  have := (full_list (fun _ => 0) D.n
    ((List.range D.n).map fun i => (D.site (i*D.d : Nat)).val)
    (map_nodup (List.nodup_range _) fun i hi j hj h =>
      span_inj co (List.mem_range.1 hi) (List.mem_range.1 hj) (Fin.ext h)) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.1 hx
      exact (D.site _).isLt)).2 (by simp)
  obtain ⟨i,hi,e⟩ := List.mem_map.1 (this.1 v.val v.isLt)
  exact ⟨i,List.mem_range.1 hi,Fin.ext e.symm⟩

/-! ## A program that gathers every arrangement -/

theorem endAim_append (s t : List Act) : ∀ p, D.endAim p (s ++ t) = D.endAim (D.endAim p s) t := by
  induction s with
  | nil => intro p; rfl
  | cons a s ih => intro p; cases a <;> exact ih _

theorem trail_append (s t : List Act) : ∀ p,
    D.trail p (s ++ t) = D.trail p s ++ D.trail (D.endAim p s) t := by
  induction s with
  | nil => intro p; rfl
  | cons a s ih =>
    intro p
    cases a with
    | cw => exact ih _
    | ccw => exact ih _
    | tip w => exact congrArg _ (ih _)

theorem turn_to (p q : Fin D.n) : ∃ s, D.endAim p s = q ∧ D.trail p s = [] := by
  obtain ⟨x,rfl⟩ := site_cases p
  have : ∀ k x, D.endAim (D.site x) (List.replicate k .cw) = D.site (x + k) ∧
      D.trail (D.site x) (List.replicate k .cw) = [] := by
    intro k
    induction k with
    | zero => intro x; exact ⟨congrArg D.site (by omega),rfl⟩
    | succ k ih =>
      intro x
      have ⟨a,b⟩ := ih (x+1)
      rw [List.replicate_succ,endAim,trail,site_add]
      exact ⟨a.trans (congrArg _ (by omega)),b⟩
  have ⟨a,b⟩ := this ((q.val - x) % D.n).toNat x
  refine ⟨_,?_,b⟩
  rw [a]
  have := D.npos
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  conv => rhs; rw [← site_val q]
  rw [site_eq]
  have := Int.emod_add_ediv (q.val - x) D.n
  exact ⟨-(((q.val : Int) - x) / D.n),by rw [Int.mul_neg]; omega⟩

/-- From every position some program brings all washers home, whatever bays they lie in, and leaves
the pointer wherever we like. -/
theorem gather (co : Nat.gcd D.n D.d = 1) (p q : Fin D.n) :
    ∃ s, D.endAim p s = q ∧ ∀ v, follow (D.trail p s) v = D.home := by
  have chain : ∀ m p, ∃ s, ∀ i, i ≤ m →
      follow (D.trail p s) (D.site (i*D.d : Nat)) = D.home := by
    intro m
    induction m with
    | zero =>
      intro p
      refine ⟨[],fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      exact congrArg D.site (by simp)
    | succ m ih =>
      intro p
      obtain ⟨t,a,b⟩ := turn_to p (D.site ((m+1)*D.d : Nat))
      obtain ⟨s,h⟩ := ih (D.site ((m+1)*D.d : Nat))
      refine ⟨t ++ .tip .L :: s,fun i hi => ?_⟩
      rw [trail_append,a,b]
      show follow (D.trail _ s) (if D.site (i*D.d : Nat) = D.site ((m+1)*D.d : Nat)
        then D.under .L (D.site ((m+1)*D.d : Nat)) else D.site (i*D.d : Nat)) = _
      have un : D.under .L (D.site ((m+1)*D.d : Nat)) = D.site (m*D.d : Nat) := by
        rw [under,site_add]
        congr 1
        simp only [reach,Nat.add_mul]
        omega
      split
      · rw [un]; exact h m (by omega)
      · next ne =>
        have : i ≠ m+1 := fun e => ne (by rw [e])
        exact h i (by omega)
  obtain ⟨s,h⟩ := chain D.n p
  obtain ⟨t,a,b⟩ := turn_to (D.endAim p s) q
  refine ⟨s ++ t,by rw [endAim_append,a],fun v => ?_⟩
  obtain ⟨i,hi,rfl⟩ := span_all co v
  rw [trail_append,b,List.append_nil]
  exact h i (by omega)

end Dial

/-! ## Watching one undo -/

/-- A reversible mechanism for the readings `R` and the commands `A`, where command `a` turns the
reading `r` into `f a r`. It has hidden seats, any number of them, and every seat shows a reading.
Command `a` has `b a` branches. A branch leads different seats to different seats, so it can be
taken backwards. At every seat exactly one branch of the command works, and it leads to a seat with
the right reading. -/
structure Kit (R A : Type) (f : A → R → R) (b : A → Nat) where
  Seat : Type
  shows : Seat → R
  every : ∀ r, ∃ s, shows s = r
  way : (a : A) → Fin (b a) → Seat → Option Seat
  inj : ∀ a i s s' t, way a i s = some t → way a i s' = some t → s = s'
  works : ∀ a s, ∃ i t, way a i s = some t ∧ shows t = f a (shows s) ∧
    ∀ j t', way a j s = some t' → j = i

section
variable {R A : Type} {f : A → R → R} {b : A → Nat}

/-- The reading after a word of commands. -/
def after (f : A → R → R) : List A → R → R
  | [], r => r
  | a :: w, r => after f w (f a r)

/-- The mechanism goes from seat to seat along a word of commands. -/
inductive Kit.Walk (K : Kit R A f b) : List A → K.Seat → K.Seat → Prop where
  | stop (s) : Walk K [] s s
  | go {a w s t u} (i) : K.way a i s = some t → Walk K w t u → Walk K (a :: w) s u

/-- From the seat `start`, play any word of commands and then take one command `a` back. Every
reading from which `a` leads to the present reading can come up. -/
def Kit.Returns (K : Kit R A f b) (start : K.Seat) : Prop :=
  ∀ w a r, f a r = after f w (K.shows start) →
    ∃ s, K.Walk w start s ∧ ∃ i s', K.way a i s' = some s ∧ K.shows s' = r

theorem Kit.step (K : Kit R A f b) {a i s t} (h : K.way a i s = some t) :
    K.shows t = f a (K.shows s) ∧ ∀ j t', K.way a j s = some t' → t' = t := by
  obtain ⟨k,u,x,y,z⟩ := K.works a s
  have := z i t h; subst this
  rw [h] at x; cases x
  refine ⟨y,fun j t' g => ?_⟩
  have := z j t' g; subst this
  rw [h] at g; cases g; rfl

theorem Kit.Walk.unique {K : Kit R A f b} {w s t} (h : K.Walk w s t) : ∀ {u}, K.Walk w s u → u = t := by
  induction h with
  | stop => intro u g; cases g; rfl
  | go _ x _ ih =>
    intro u g
    cases g with
    | go j y g =>
      have := (K.step x).2 j _ y; subst this
      exact ih g

/-- If `m` different readings lead to the reading after some word, `m` branches are needed. -/
theorem Kit.needs (K : Kit R A f b) {start : K.Seat} (ret : K.Returns start) (w : List A) (a : A)
    (m : Nat) (g : Nat → R) (inj : ∀ i j, i < m → j < m → g i = g j → i = j)
    (to : ∀ i, i < m → f a (g i) = after f w (K.shows start)) : m ≤ b a := by
  have pick : ∀ i, ∃ c : Nat, i < m → c < b a ∧ ∃ h : c < b a, ∃ s s', K.Walk w start s ∧
      K.way a ⟨c,h⟩ s' = some s ∧ K.shows s' = g i := by
    intro i
    by_cases h : i < m
    · obtain ⟨s,x,j,s',y,z⟩ := ret w a (g i) (to i h)
      exact ⟨j.val,fun _ => ⟨j.isLt,j.isLt,s,s',x,y,z⟩⟩
    · exact ⟨0,fun k => absurd k h⟩
  have ⟨c,hc⟩ := Classical.axiomOfChoice pick
  refine count_le c (fun i hi => (hc i hi).1) fun i j hi hj e => inj i j hi hj ?_
  obtain ⟨_,_,s,s',x,y,z⟩ := hc i hi
  obtain ⟨_,_,t,t',x',y',z'⟩ := hc j hj
  have := x.unique x'; subst this
  rw [← z,← z']
  have : ∀ {c d : Nat} (_ : c = d) (hc : c < b a) (hd : d < b a), K.way a ⟨c,hc⟩ s' = some t →
      K.way a ⟨d,hd⟩ t' = some t → s' = t' := by
    intro _ _ e _ _ x y; subst e; exact K.inj a _ _ _ _ x y
  rw [this e _ _ y y']

/-- One seat per reading is enough if the readings with a common next reading get different
branches. -/
def Kit.plain (f : A → R → R) (b : A → Nat) (label : (a : A) → R → Fin (b a))
    (apart : ∀ a r r', f a r = f a r' → label a r = label a r' → r = r') : Kit R A f b where
  Seat := R
  shows := id
  every := fun r => ⟨r,rfl⟩
  way := fun a i r => if label a r = i then some (f a r) else none
  inj := by
    intro a i s s' t x y
    dsimp only at x y
    split at x <;> split at y <;> simp at x y
    next h h' => exact apart a s s' (x.trans y.symm) (h.trans h'.symm)
  works := by
    intro a r
    refine ⟨label a r,f a r,if_pos rfl,rfl,fun j t h => ?_⟩
    dsimp only at h
    split at h
    · next e => exact e.symm
    · simp at h

theorem Kit.plain_returns (label : (a : A) → R → Fin (b a))
    (apart : ∀ a r r', f a r = f a r' → label a r = label a r' → r = r') (start : R) :
    (Kit.plain f b label apart).Returns start := by
  have walk : ∀ w r, (Kit.plain f b label apart).Walk w r (after f w r) := by
    intro w
    induction w with
    | nil => intro r; exact .stop _
    | cons a w ih => intro r; exact .go (label a r) (if_pos rfl) (ih _)
  intro w a r h
  refine ⟨_,walk w start,label a r,r,?_,rfl⟩
  show (if label a r = label a r then some (f a r) else none) = _
  rw [if_pos rfl,h]; rfl

end

namespace Dial
variable {D : Dial}

theorem click_inj {p q : Fin D.n} {c : Int} (h : D.site (p.val + c) = D.site (q.val + c)) :
    p = q := by
  rw [site_eq] at h
  rw [← site_val p,← site_val q,site_eq]
  have : (p.val : Int) + c - (q.val + c) = p.val - q.val := by omega
  rwa [this] at h

/-- The bay from which wing `w` reaches home. -/
def before (D : Dial) (w : Wing) : Fin D.n := D.site (-D.reach w)

theorem before_under (w : Wing) : D.under w (D.before w) = D.home := by
  rw [under,before,site_add]
  exact congrArg D.site (by omega)

theorem before_ne (w : Wing) : D.before w ≠ D.home := by
  have := under_ne w (D.before w)
  rwa [before_under] at this

/-! ### Pile heights -/

/-- A reading of pile heights: the pointer and `n` washers in `n` bays. -/
def Heights (D : Dial) := { t : Table D.n // sum t.piles D.bays = D.n }

theorem act_sum (a : Act) (t : Table D.n) : sum (D.act a t).piles D.bays = sum t.piles D.bays := by
  cases a with
  | cw => rfl
  | ccw => rfl
  | tip w => exact sum_tip bays_nodup bays_all (under_ne w t.aim) t.piles

/-- An action on readings of pile heights. -/
def move (D : Dial) (a : Act) (t : D.Heights) : D.Heights := ⟨D.act a t.1,(act_sum a t.1).trans t.2⟩

theorem le_sum {f : Fin D.n → Nat} (v : Fin D.n) : f v ≤ sum f D.bays := by
  have := bays_all v
  generalize D.bays = l at this
  induction l with
  | nil => simp at this
  | cons a l ih =>
    rw [sum]
    rcases List.mem_cons.1 this with rfl | h
    · omega
    · have := ih h; omega

theorem after_move (s : List Act) : ∀ t : D.Heights, (after D.move s t).1 = D.run s t.1 := by
  induction s with
  | nil => intro t; rfl
  | cons a _ ih => intro t; exact ih _

/-- `i` washers under the pointer, the others at home. -/
def splitAt (D : Dial) (w : Wing) (i : Nat) : Table D.n :=
  ⟨D.before w,fun v => if D.before w = v then i else if D.home = v then D.n - i else 0⟩

theorem splitAt_sum (w : Wing) {i : Nat} (h : i ≤ D.n) : sum (D.splitAt w i).piles D.bays = D.n := by
  have : (D.splitAt w i).piles =
      fun v => (if D.before w = v then i else 0) + if D.home = v then D.n - i else 0 := by
    funext v
    unfold splitAt
    by_cases e : D.before w = v
    · have : ¬ D.home = v := fun e' => before_ne w (e.trans e'.symm)
      simp [e,this]
    · simp [e]
  rw [this,sum_add,sum_one bays_nodup (bays_all _),sum_one bays_nodup (bays_all _)]
  omega

/-- **Undo for pile heights.** From a full tower there are `n+1` ways back, one for each number of
washers that may have come last. However many seats a mechanism has, it can take any action back
once, after any program, to every position that leads there, exactly when it has `n+1` branches
for each wing and one for each click. -/
theorem undo_heights (co : Nat.gcd D.n D.d = 1) (b : Act → Nat) (r : D.Heights) :
    (∃ K : Kit D.Heights Act D.move b, ∃ s, K.shows s = r ∧ K.Returns s) ↔
      1 ≤ b .cw ∧ 1 ≤ b .ccw ∧ ∀ w, D.n + 1 ≤ b (.tip w) := by
  constructor
  · intro ⟨K,s,e,ret⟩
    have one : ∀ a, 1 ≤ b a := by
      intro a
      obtain ⟨i,_⟩ := K.works a s
      have := i.isLt; omega
    refine ⟨one _,one _,fun w => ?_⟩
    obtain ⟨t,x,y⟩ := gather co r.1.aim (D.before w)
    have aft : ∀ v, v ≠ D.home → (D.run t r.1).piles v = 0 := by
      intro v hv
      rw [run_eq]
      apply Classical.byContradiction
      intro ne
      obtain ⟨u,_,e⟩ := (play_pos _ _ (trail_no t _) v).1 (Nat.pos_of_ne_zero ne)
      exact hv (e ▸ y u)
    have tower : (D.run t r.1).piles D.home = D.n := by
      have s := (after D.move t r).2
      rw [after_move] at s
      have : (D.run t r.1).piles = fun v => if D.home = v then (D.run t r.1).piles D.home else 0 := by
        funext v; split
        · next h => rw [h]
        · next h => exact aft v (Ne.symm h)
      rw [this,sum_one bays_nodup (bays_all _)] at s
      exact s
    refine K.needs ret t (.tip w) (D.n+1)
      (fun i => if h : i ≤ D.n then ⟨D.splitAt w i,splitAt_sum w h⟩ else r) ?_ ?_
    · intro i j hi hj h
      simp only [show i ≤ D.n by omega,show j ≤ D.n by omega,dif_pos] at h
      have := congrArg (fun t => t.1.piles (D.before w)) h
      simpa [splitAt] using this
    · intro i hi
      simp only [show i ≤ D.n by omega,dif_pos,e]
      apply Subtype.ext
      rw [after_move]
      show D.act (.tip w) (D.splitAt w i) = _
      have aim : (D.run t r.1).aim = D.before w := by rw [run_eq]; exact x
      have piles : (D.act (.tip w) (D.splitAt w i)).piles = (D.run t r.1).piles := by
        funext v
        show tip (D.before w,D.under w (D.before w)) _ v = _
        rw [before_under]
        unfold tip
        by_cases h1 : v = D.before w
        · subst h1; rw [if_pos rfl,aft _ (before_ne w)]
        · rw [if_neg h1]
          by_cases h2 : v = D.home
          · subst h2
            rw [if_pos rfl,tower]
            simp [splitAt,before_ne w]
            omega
          · rw [if_neg h2,aft v h2]
            simp [splitAt,Ne.symm h1,Ne.symm h2]
      generalize D.run t r.1 = T at aim piles
      cases T; cases aim; cases piles; rfl
  · intro ⟨c1,c2,c3⟩
    let label : (a : Act) → D.Heights → Fin (b a) := fun a t => match a with
      | .cw => ⟨0,c1⟩
      | .ccw => ⟨0,c2⟩
      | .tip w => ⟨t.1.piles t.1.aim,by
          have := le_sum (f := t.1.piles) t.1.aim
          have := t.2; have := c3 w; omega⟩
    have apart : ∀ a r r', D.move a r = D.move a r' → label a r = label a r' → r = r' := by
      intro a ⟨⟨p,t⟩,x⟩ ⟨⟨p',t'⟩,y⟩ h l
      have h := congrArg Subtype.val h
      apply Subtype.ext
      cases a with
      | cw =>
        have h := Table.mk.inj h
        have := click_inj (c := 1) h.1
        have e := h.2
        dsimp only at this e
        subst this; subst e; rfl
      | ccw =>
        have h := Table.mk.inj h
        have := click_inj (c := -1) h.1
        have e := h.2
        dsimp only at this e
        subst this; subst e; rfl
      | tip w =>
        have h := Table.mk.inj h
        have aim : p = p' := h.1
        subst aim
        have l : t p = t' p := congrArg Fin.val l
        have e : t = t' := by
          funext v
          have g := congrFun h.2 v
          simp only [tip] at g
          by_cases h1 : v = p
          · rw [h1]; exact l
          · rw [if_neg h1,if_neg h1] at g
            by_cases h2 : v = D.under w p
            · rw [if_pos h2,if_pos h2,l] at g
              rw [h2]; omega
            · rwa [if_neg h2,if_neg h2] at g
        subst e; rfl
    exact ⟨Kit.plain D.move b label apart,r,rfl,Kit.plain_returns label apart r⟩

/-! ### Named washers -/

/-- A reading with named washers: the pointer and the bay of each of the `n` washers. The order
inside a pile is not read. -/
structure Named (n : Nat) where
  aim : Fin n
  lies : Fin n → Fin n

/-- An action on readings with named washers. -/
def name (D : Dial) : Act → Named D.n → Named D.n
  | .cw, t => ⟨D.site (t.aim.val + 1),t.lies⟩
  | .ccw, t => ⟨D.site (t.aim.val - 1),t.lies⟩
  | .tip w, t => ⟨t.aim,fun i => if t.lies i = t.aim then D.under w t.aim else t.lies i⟩

theorem after_name (s : List Act) : ∀ t : Named D.n,
    after D.name s t = ⟨D.endAim t.aim s,fun i => follow (D.trail t.aim s) (t.lies i)⟩ := by
  induction s with
  | nil => intro t; rfl
  | cons a s ih => intro t; rw [after,ih]; cases a <;> rfl

/-- A number whose binary digits are the answers of `f`. -/
def code (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => code f m + if f m then 2^m else 0

theorem code_lt (f : Nat → Bool) : ∀ m, code f m < 2^m
  | 0 => by simp [code]
  | m+1 => by
    have := code_lt f m
    rw [code,Nat.pow_succ]
    split <;> omega

theorem code_inj {f g : Nat → Bool} : ∀ {m}, code f m = code g m → ∀ i, i < m → f i = g i
  | 0, _ => fun i h => by omega
  | m+1, e => by
    have a := code_lt f m
    have b := code_lt g m
    rw [code,code] at e
    have t : f m = g m := by
      cases h : f m <;> cases h' : g m <;> simp [h,h'] at e ⊢ <;> omega
    rw [t] at e
    have e : code f m = code g m := by omega
    intro i h
    by_cases q : i = m
    · rw [q]; exact t
    · exact code_inj e i (by omega)

/-- **Undo for named washers.** From a full tower there are `2^n` ways back, one for each set of
washers that may have come last, and `2^n` branches for each wing are necessary and sufficient. -/
theorem undo_named (co : Nat.gcd D.n D.d = 1) (b : Act → Nat) (r : Named D.n) :
    (∃ K : Kit (Named D.n) Act D.name b, ∃ s, K.shows s = r ∧ K.Returns s) ↔
      1 ≤ b .cw ∧ 1 ≤ b .ccw ∧ ∀ w, 2^D.n ≤ b (.tip w) := by
  constructor
  · intro ⟨K,s,e,ret⟩
    have one : ∀ a, 1 ≤ b a := by
      intro a
      obtain ⟨i,_⟩ := K.works a s
      have := i.isLt; omega
    refine ⟨one _,one _,fun w => ?_⟩
    obtain ⟨t,x,y⟩ := gather co r.aim (D.before w)
    refine K.needs ret t (.tip w) (2^D.n)
      (fun c => ⟨D.before w,fun i => if c.testBit i.val then D.before w else D.home⟩) ?_ ?_
    · intro i j hi hj h
      have h := (Named.mk.inj h).2
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < D.n
      · have := congrFun h ⟨k,hk⟩
        simp only at this
        cases a : i.testBit k <;> cases c : j.testBit k <;> simp [a,c] at this ⊢
        · exact before_ne w this.symm
        · exact before_ne w this
      · have le : 2^D.n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega),Nat.testBit_lt_two_pow (by omega)]
    · intro i _
      rw [e,after_name,x]
      show Named.mk _ _ = _
      congr 1
      funext v
      rw [y]
      by_cases h : i.testBit v.val <;> simp [h,before_under,Ne.symm (before_ne w)]
  · intro ⟨c1,c2,c3⟩
    let moved : Named D.n → Nat → Bool := fun t i =>
      if h : i < D.n then decide (t.lies ⟨i,h⟩ = t.aim) else false
    let label : (a : Act) → Named D.n → Fin (b a) := fun a t => match a with
      | .cw => ⟨0,c1⟩
      | .ccw => ⟨0,c2⟩
      | .tip w => ⟨code (moved t) D.n,Nat.lt_of_lt_of_le (code_lt _ _) (c3 w)⟩
    have apart : ∀ a r r', D.name a r = D.name a r' → label a r = label a r' → r = r' := by
      intro a ⟨p,t⟩ ⟨p',t'⟩ h l
      cases a with
      | cw =>
        have h := Named.mk.inj h
        have := click_inj (c := 1) h.1
        have e := h.2
        dsimp only at this e
        rw [this,e]
      | ccw =>
        have h := Named.mk.inj h
        have := click_inj (c := -1) h.1
        have e := h.2
        dsimp only at this e
        rw [this,e]
      | tip w =>
        have h := Named.mk.inj h
        have aim : p = p' := h.1
        subst aim
        have l := code_inj (congrArg Fin.val l)
        have e : t = t' := by
          funext v
          have g := congrFun h.2 v
          have l := l v.val v.isLt
          simp only [moved,v.isLt,dif_pos,decide_eq_decide] at l
          simp only at g
          by_cases h1 : t v = p
          · rw [h1,(l.1 h1)]
          · rwa [if_neg h1,if_neg fun h => h1 (l.2 h)] at g
        rw [e]
    exact ⟨Kit.plain D.name b label apart,r,rfl,Kit.plain_returns label apart r⟩

end Dial

namespace Dial
variable {D : Dial}

/-! ## The price of the clicks -/

/-- The clicks from the bay gathered last to the next one, when `k` bays are gathered: the smaller
of `d` and the distance of `k*d` to the multiples of `n`. -/
def hop (D : Dial) (k : Nat) : Nat := min D.d (min (k*D.d % D.n) (D.n - k*D.d % D.n))

/-- All clicks until `m` bays are gathered. -/
def paid (D : Dial) : Nat → Nat
  | 0 => 0
  | m+1 => D.paid m + D.hop m

theorem sum_range (f : Nat → Nat) (n : Nat) :
    sum f (List.range (n+1)) = sum f (List.range n) + f n := by
  rw [List.range_succ]
  generalize List.range n = r
  induction r with
  | nil => simp [sum]
  | cons a r ih => rw [List.cons_append,sum,ih,sum]; omega

theorem paid_sum (m : Nat) : D.paid m = sum D.hop (List.range m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [paid,sum_range,ih]

theorem count_range (a b : Nat) : ∀ n, sum (fun r => if a ≤ r ∧ r < b then 1 else 0) (List.range n) =
    min n b - a
  | 0 => by simp [sum]
  | n+1 => by
    rw [sum_range,count_range a b n]
    split <;> omega

theorem triangle (n : Nat) : ∀ d, 2*d < n →
    sum (fun r => min d (min r (n-r))) (List.range n) = d*(n-d)
  | 0, _ => by rw [sum_zero fun a _ => Nat.zero_min _]; simp
  | d+1, h => by
    have ih := triangle n d (by omega)
    have : (fun r => min (d+1) (min r (n-r))) =
        fun r => min d (min r (n-r)) + if d+1 ≤ r ∧ r < n-d then 1 else 0 := by
      funext r; split <;> omega
    rw [this,sum_add,ih,count_range]
    have e : n-d = (n-(d+1)) + 1 := by omega
    rw [Nat.add_mul,e,Nat.mul_add]
    generalize d*(n-(d+1)) = z
    omega

/-- **The sum of the distances.** On a coprime ring all clicks together are `d(n-d)`. -/
theorem paid_all (co : Nat.gcd D.n D.d = 1) : D.paid D.n = D.d*(D.n-D.d) := by
  rw [paid_sum,← triangle D.n D.d D.room]
  have nd : ((List.range D.n).map fun i => i*D.d % D.n).Nodup := by
    apply map_nodup (List.nodup_range _)
    intro i hi j hj h
    refine span_inj co (List.mem_range.1 hi) (List.mem_range.1 hj) ?_
    rw [site_eq,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.ofNat_emod,← Int.ofNat_emod,h]
  have := (full_list (fun r => min D.d (min r (D.n-r))) D.n _ nd (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ D.npos)).2 (by simp)
  rw [← this.2]
  generalize List.range D.n = l
  clear this nd
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum,ih]; rfl

/-! ## Distances on the ring -/

/-- The distance of a number to the multiples of `n`. -/
def nrm (D : Dial) (z : Int) : Int := min (z % D.n) (D.n - z % D.n)

theorem nrm_eq {z k r : Int} (e : z = D.n*k + r) (lo : 0 ≤ r) (hi : r ≤ D.n) :
    D.nrm z = min r (D.n - r) := by
  have := D.npos
  unfold nrm
  by_cases h : r = D.n
  · have : z % D.n = 0 := Int.emod_eq_zero_of_dvd ⟨k+1,by rw [Int.mul_add]; omega⟩
    rw [this]; omega
  · have : z % D.n = r := by
      rw [e,Int.add_comm,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt lo (by omega)
    rw [this]

theorem split_n (D : Dial) (z : Int) : ∃ k r : Int, z = D.n*k + r ∧ 0 ≤ r ∧ r < D.n := by
  have := D.npos
  exact ⟨z / D.n,z % D.n,(Int.ediv_add_emod _ _).symm,Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega)⟩

theorem nrm_nonneg (z : Int) : 0 ≤ D.nrm z := by
  obtain ⟨k,r,e,a,b⟩ := D.split_n z
  rw [nrm_eq e a (by omega)]; omega

theorem nrm_step (z : Int) : D.nrm (z+1) ≤ D.nrm z + 1 ∧ D.nrm z ≤ D.nrm (z+1) + 1 := by
  obtain ⟨k,r,e,a,b⟩ := D.split_n z
  rw [nrm_eq e a (by omega),nrm_eq (z := z+1) (k := k) (r := r+1) (by omega) (by omega) (by omega)]
  omega

theorem nrm_neg (z : Int) : D.nrm (-z) = D.nrm z := by
  obtain ⟨k,r,e,a,b⟩ := D.split_n z
  rw [nrm_eq e a (by omega),nrm_eq (z := -z) (k := -k-1) (r := D.n-r)
    (by rw [Int.mul_sub,Int.mul_neg]; omega) (by omega) (by omega)]
  omega

theorem nrm_shift {z y : Int} (h : (D.n : Int) ∣ z - y) : D.nrm z = D.nrm y := by
  obtain ⟨j,h⟩ := h
  obtain ⟨k,r,e,a,b⟩ := D.split_n y
  rw [nrm_eq e a (by omega),nrm_eq (z := z) (k := k+j) (r := r)
    (by rw [Int.mul_add]; omega) (by omega) (by omega)]

theorem nrm_zero {x y : Int} (h : D.site x = D.site y) : D.nrm (x-y) = 0 := by
  have h : (D.n : Int) ∣ x - y - 0 := by simpa using site_eq.1 h
  rw [nrm_shift h,nrm_eq (k := 0) (r := 0) (by omega) (by omega) (by omega)]; omega

theorem nrm_span : D.nrm D.d = D.d := by
  have := D.room
  rw [nrm_eq (k := 0) (r := D.d) (by omega) (by omega) (by omega)]; omega

theorem mod_split (D : Dial) (m : Nat) :
    (m : Int)*D.d = D.n*(m*D.d/D.n : Nat) + (m*D.d % D.n : Nat) := by
  have := Nat.div_add_mod (m*D.d) D.n
  rw [← Int.ofNat_mul,← Int.ofNat_mul]
  omega

theorem nrm_mul (m : Nat) :
    D.nrm (m*D.d) = min ((m*D.d % D.n : Nat) : Int) (D.n - (m*D.d % D.n : Nat)) := by
  have := Nat.mod_lt (m*D.d) D.npos
  exact nrm_eq (D.mod_split m) (by omega) (by omega)

/-! ## Gathered bays form an interval -/

/-- The bays `lo, lo+d, ..., lo+(m-1)d`. -/
def Row (D : Dial) (lo : Int) (m : Nat) (v : Fin D.n) : Prop :=
  ∃ u : Nat, u < m ∧ v = D.site (lo + u*D.d)

/-- The clicks from `x` to the nearer one of the two bays that can join the row next. -/
def gap (D : Dial) (x lo : Int) (m : Nat) : Int :=
  min (D.nrm (x - (lo - D.d))) (D.nrm (x - (lo + m*D.d)))

theorem gap_nonneg (x lo : Int) (m : Nat) : 0 ≤ D.gap x lo m := by
  have := nrm_nonneg (D := D) (x - (lo - D.d))
  have := nrm_nonneg (D := D) (x - (lo + m*D.d))
  unfold gap; omega

theorem gap_step (x lo : Int) (m : Nat) :
    D.gap (x+1) lo m ≤ D.gap x lo m + 1 ∧ D.gap x lo m ≤ D.gap (x+1) lo m + 1 := by
  have a := nrm_step (D := D) (x - (lo - D.d))
  have b := nrm_step (D := D) (x - (lo + m*D.d))
  have e : x - (lo - D.d) + 1 = x + 1 - (lo - D.d) := by omega
  have f : x - (lo + m*D.d) + 1 = x + 1 - (lo + m*D.d) := by omega
  rw [e] at a; rw [f] at b
  unfold gap; omega

theorem row_new (co : Nat.gcd D.n D.d = 1) {lo : Int} {m : Nat} (h : m < D.n) :
    ¬ D.Row lo m (D.site (lo + m*D.d)) := by
  intro ⟨u,hu,e⟩
  have : m = u := span_inj co h (by omega) (by
    rw [site_eq] at e ⊢
    have t : lo + (m:Int)*D.d - (lo + u*D.d) = (m*D.d : Nat) - (u*D.d : Nat) := by
      rw [Int.ofNat_mul,Int.ofNat_mul]; omega
    rwa [t] at e)
  omega

/-- A bay outside the row with a neighbour in the row is one of the two next bays. -/
theorem edge {lo x : Int} {m : Nat} {w : Wing} (out : ¬ D.Row lo m (D.site x))
    (near : D.Row lo m (D.under w (D.site x))) :
    (w = .R ∧ D.site x = D.site (lo - D.d)) ∨ (w = .L ∧ D.site x = D.site (lo + m*D.d)) := by
  obtain ⟨u,hu,e⟩ := near
  rw [under,site_add,site_eq] at e
  cases w with
  | R =>
    left
    refine ⟨rfl,?_⟩
    have : u = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨t,rfl⟩ : ∃ t, u = t+1 := ⟨u-1,by omega⟩
      apply out
      refine ⟨t,by omega,site_eq.2 ?_⟩
      have a : x + D.reach .R - (lo + ((t+1 : Nat) : Int)*D.d) = x - (lo + t*D.d) := by
        rw [Int.ofNat_succ,Int.add_mul]; simp only [reach]; omega
      rwa [a] at e
    subst this
    rw [site_eq]
    have a : x + D.reach .R - (lo + ((0 : Nat) : Int)*D.d) = x - (lo - D.d) := by
      simp only [reach]; simp; omega
    rwa [a] at e
  | L =>
    right
    have a : x + D.reach .L - (lo + (u : Int)*D.d) = x - (lo + ((u+1 : Nat) : Int)*D.d) := by
      rw [Int.ofNat_succ,Int.add_mul]; simp only [reach]; omega
    rw [a] at e
    have : u+1 = m := by
      apply Classical.byContradiction
      intro ne
      exact out ⟨u+1,by omega,site_eq.2 e⟩
    subst this
    exact ⟨rfl,site_eq.2 e⟩

theorem row_low {lo x : Int} {m : Nat} (h : D.site x = D.site (lo - D.d)) (v : Fin D.n) :
    D.Row x (m+1) v ↔ v = D.site x ∨ D.Row lo m v := by
  have mv : ∀ u : Nat, D.site (x + ((u+1 : Nat) : Int)*D.d) = D.site (lo + u*D.d) := by
    intro u
    rw [site_eq] at h ⊢
    have a : x + ((u+1 : Nat) : Int)*D.d - (lo + u*D.d) = x - (lo - D.d) := by
      rw [Int.ofNat_succ,Int.add_mul]; omega
    rwa [a]
  constructor
  · intro ⟨u,hu,e⟩
    cases u with
    | zero => left; rw [e]; congr 1; simp
    | succ u => right; exact ⟨u,by omega,by rw [e,mv]⟩
  · intro h
    rcases h with h | ⟨u,hu,e⟩
    · exact ⟨0,by omega,by rw [h]; congr 1; simp⟩
    · exact ⟨u+1,by omega,by rw [e,mv]⟩

theorem row_high {lo lo' x : Int} {m : Nat} (h : D.site x = D.site (lo + m*D.d))
    (h' : lo' = x - m*D.d) (v : Fin D.n) :
    D.Row lo' (m+1) v ↔ v = D.site x ∨ D.Row lo m v := by
  have mv : ∀ u : Nat, D.site (lo' + (u : Int)*D.d) = D.site (lo + u*D.d) := by
    intro u
    rw [site_eq] at h ⊢
    have a : lo' + (u : Int)*D.d - (lo + u*D.d) = x - (lo + m*D.d) := by omega
    rwa [a]
  constructor
  · intro ⟨u,hu,e⟩
    by_cases q : u = m
    · left; rw [e,q]; congr 1; omega
    · right; exact ⟨u,by omega,by rw [e,mv]⟩
  · intro h
    rcases h with h | ⟨u,hu,e⟩
    · exact ⟨m,by omega,by rw [h]; congr 1; omega⟩
    · exact ⟨u,by omega,by rw [e,mv]⟩

theorem hop_int (m : Nat) : (D.hop m : Int) = min (D.d : Int) (D.nrm (m*D.d)) := by
  have := Nat.mod_lt (m*D.d) D.npos
  rw [nrm_mul]; unfold hop; omega

/-- At either end of a row of `m` bays the next bay is `hop m` clicks away. -/
theorem gap_low (x : Int) (m : Nat) : D.gap x x m = D.hop m := by
  rw [hop_int,gap]
  have a : x - (x - (D.d : Int)) = D.d := by omega
  have b : x - (x + (m:Int)*D.d) = -(m*D.d) := by omega
  rw [a,b,nrm_span,nrm_neg]

theorem gap_high {x lo : Int} {m : Nat} (h : lo = x - m*D.d) : D.gap x lo (m+1) = D.hop (m+1) := by
  rw [hop_int,gap]
  have a : x - (lo - (D.d : Int)) = ((m+1 : Nat) : Int)*D.d := by
    rw [Int.ofNat_succ,Int.add_mul]; omega
  have b : x - (lo + ((m+1 : Nat):Int)*D.d) = -D.d := by
    rw [Int.ofNat_succ,Int.add_mul]; omega
  rw [a,b,nrm_neg,nrm_span]; omega

/-! ## No program is cheaper -/

/-- Read a program backwards. `G` holds the bays from which a washer still gets home, the pointer
stands at `p`, and in the end every bay must have joined. -/
def Grown (D : Dial) : Fin D.n → (Fin D.n → Prop) → List Act → Prop
  | _, G, [] => ∀ v, G v
  | p, G, .cw :: R => D.Grown (D.site (p.val - 1)) G R
  | p, G, .ccw :: R => D.Grown (D.site (p.val + 1)) G R
  | p, G, .tip w :: R => D.Grown p (fun v => G v ∨ (v = p ∧ G (D.under w p))) R

theorem clickCount_cons (a : Act) (s : List Act) :
    clickCount (a :: s) = clickCount s + if isTip a then 0 else 1 := by
  rw [clickCount,List.countP_cons]; cases a <;> rfl

/-- The clicks still to come, when the gathered bays lie in a row of `m`. -/
theorem price (co : Nat.gcd D.n D.d = 1) : ∀ (R : List Act) (x : Int) (G : Fin D.n → Prop)
    (lo : Int) (m : Nat), m < D.n → (∀ v, G v → D.Row lo m v) → D.Grown (D.site x) G R →
      (D.paid D.n : Int) + D.gap x lo m ≤ clickCount R + D.paid (m+1)
  | [], _, _, _, _, lt, sub, g => absurd (sub _ (g _)) (row_new co lt)
  | .cw :: R, x, G, lo, m, lt, sub, g => by
    have g : D.Grown (D.site ((D.site x).val - 1)) G R := g
    rw [Int.sub_eq_add_neg,site_add] at g
    have := price co R _ G lo m lt sub g
    have s := (gap_step (D := D) (x + -1) lo m).1
    rw [show x + -1 + 1 = x by omega] at s
    rw [clickCount_cons]; simp only [isTip]; simp; omega
  | .ccw :: R, x, G, lo, m, lt, sub, g => by
    have g : D.Grown (D.site ((D.site x).val + 1)) G R := g
    rw [site_add] at g
    have := price co R _ G lo m lt sub g
    have s := (gap_step (D := D) x lo m).2
    rw [clickCount_cons]; simp only [isTip]; simp; omega
  | .tip w :: R, x, G, lo, m, lt, sub, g => by
    have g : D.Grown (D.site x) _ R := g
    rw [clickCount_cons]
    simp only [isTip,if_true,Nat.add_zero]
    by_cases new : ¬ D.Row lo m (D.site x) ∧ D.Row lo m (D.under w (D.site x))
    · have last : ∀ lo', (∀ v, D.Row lo' (m+1) v ↔ v = D.site x ∨ D.Row lo m v) →
          D.gap x lo' (m+1) = D.hop (m+1) → D.gap x lo m = 0 →
          (D.paid D.n : Int) + D.gap x lo m ≤ clickCount R + D.paid (m+1) := by
        intro lo' row e z
        by_cases full : m+1 = D.n
        · rw [z,full]; omega
        · have := price co R x _ lo' (m+1) (by omega) (by
            intro v hv
            rw [row]
            rcases hv with h | h
            · exact .inr (sub v h)
            · exact .inl h.1) g
          rw [e,paid] at this
          omega
      rcases edge new.1 new.2 with ⟨_,e⟩ | ⟨_,e⟩
      · refine last x (row_low e) (gap_low x _) ?_
        have := nrm_zero e
        have := nrm_nonneg (D := D) (x - (lo + m*D.d))
        unfold gap; omega
      · refine last (x - m*D.d) (row_high e rfl) (gap_high rfl) ?_
        have := nrm_zero e
        have := nrm_nonneg (D := D) (x - (lo - D.d))
        unfold gap; omega
    · refine price co R x _ lo m lt (fun v hv => ?_) g
      rcases hv with h | ⟨rfl,h⟩
      · exact sub v h
      · apply Classical.byContradiction
        intro out
        exact new ⟨out,sub _ h⟩

theorem grown_of_follow (R : List Act) : ∀ (p : Fin D.n) (G : Fin D.n → Prop),
    (∀ v, G (follow (D.trail p R.reverse) v)) → D.Grown (D.endAim p R.reverse) G R := by
  induction R with
  | nil => intro p G h; exact h
  | cons a R ih =>
    intro p G h
    rw [List.reverse_cons,endAim_append]
    rw [List.reverse_cons,trail_append] at h
    have back : ∀ q : Fin D.n, D.site ((D.site (q.val + 1)).val - 1) = q ∧
        D.site ((D.site (q.val - 1)).val + 1) = q := by
      intro q
      constructor
      · rw [Int.sub_eq_add_neg,site_add,show (q.val : Int) + 1 + -1 = q.val by omega,site_val]
      · rw [site_add,show (q.val : Int) - 1 + 1 = q.val by omega,site_val]
    cases a with
    | cw =>
      show D.Grown (D.site ((D.site _).val - 1)) G R
      rw [(back _).1]
      exact ih p G (by simpa [trail] using h)
    | ccw =>
      show D.Grown (D.site ((D.site _).val + 1)) G R
      rw [(back _).2]
      exact ih p G (by simpa [trail] using h)
    | tip w =>
      refine ih p _ fun v => ?_
      have h := h v
      rw [follow_append] at h
      simp only [trail,follow] at h
      split at h
      · next e => exact .inr ⟨e,h⟩
      · exact .inl h

/-- **No reliable program is cheaper.** -/
theorem least_cost (co : Nat.gcd D.n D.d = 1) {k : Nat} {p : Fin D.n} {s : List Act}
    (h : D.Reliable k p s) :
    D.d*(D.n-D.d) ≤ clickCount s ∧ (k+1)*(D.n-1) ≤ tipCount s := by
  have ⟨e,S⟩ := reliable_iff.1 h
  constructor
  · have S0 := S _ (List.Sublist.refl _) (by omega)
    rw [gathered_iff (trail_no s p)] at S0
    have g := grown_of_follow (D := D) s.reverse p (· = D.home) (by
      rw [List.reverse_reverse]; exact S0)
    rw [List.reverse_reverse,e] at g
    have := D.room
    have := D.pos
    have := price co s.reverse 0 (· = D.home) 0 1 (by omega) (by
      intro v hv
      exact ⟨0,by omega,by rw [hv]; simp [home]⟩) g
    have one := gap_low (D := D) 0 1
    have z : D.hop 0 = 0 := by simp [hop]
    have c : clickCount s.reverse = clickCount s := by
      unfold clickCount; simp [List.countP_eq_length_filter,List.filter_reverse]
    rw [one,c,paid,paid,paid,z,paid_all co] at this
    omega
  · have := (least_tips bays_nodup bays_all (trail_no s p) S).1
    rwa [bays_length,trail_length] at this

end Dial

namespace Dial
variable {D : Dial}

/-! ## The one way to go on -/

/-- The wing that points from the bay gathered as number `m` to the bays gathered before it. -/
def inward (D : Dial) (m : Nat) : Wing := if D.d ≤ m*D.d % D.n then .L else .R

/-- The key stands at the end of the row that was gathered last. -/
def Stand (D : Dial) (m : Nat) (lo x : Int) : Prop :=
  (D.d ≤ m*D.d % D.n ∧ x = lo + m*D.d - D.d) ∨ (m*D.d % D.n < D.d ∧ x = lo)

theorem next_mod (m : Nat) : (m+1)*D.d % D.n =
    if m*D.d % D.n + D.d < D.n then m*D.d % D.n + D.d else m*D.d % D.n + D.d - D.n := by
  have := D.room
  have r := Nat.mod_lt (m*D.d) D.npos
  have : (m+1)*D.d % D.n = (m*D.d % D.n + D.d) % D.n := by rw [Nat.succ_mul,Nat.mod_add_mod]
  rw [this]
  split
  · next h => exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

theorem mod_inj (co : Nat.gcd D.n D.d = 1) {i j : Nat} (hi : i < D.n) (hj : j < D.n)
    (h : i*D.d % D.n = j*D.d % D.n) : i = j := by
  refine span_inj co hi hj ?_
  rw [site_eq,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.ofNat_emod,← Int.ofNat_emod,h]

theorem mod_pos (co : Nat.gcd D.n D.d = 1) {m : Nat} (pos : 0 < m) (lt : m < D.n) :
    0 < m*D.d % D.n := by
  apply Nat.pos_of_ne_zero
  intro z
  have := mod_inj co lt D.npos (by rw [z]; simp)
  omega

theorem ahead_top {m : Nat} {lo x t : Int} (e : x = lo + m*D.d - D.d)
    (a : -1 ≤ t) (b : t ≤ D.d) (c : (m*D.d % D.n : Nat) + t ≤ D.n) (r : 1 ≤ m*D.d % D.n) :
    D.gap (x+t) lo m = min (min ((m*D.d % D.n : Nat) + t) (D.n - (m*D.d % D.n : Nat) - t))
      (min (D.n + t - D.d) (D.d - t)) := by
  have := D.room
  have s := D.mod_split m
  unfold gap
  rw [nrm_eq (z := x + t - (lo - D.d)) (k := (m*D.d/D.n : Nat)) (r := (m*D.d % D.n : Nat) + t)
    (by omega) (by omega) (by omega),
    nrm_eq (z := x + t - (lo + m*D.d)) (k := -1) (r := D.n + t - D.d)
    (by omega) (by omega) (by omega)]
  omega

theorem ahead_low {m : Nat} {lo x t : Int} (e : x = lo)
    (a : -1 ≤ t) (b : t ≤ (m*D.d % D.n : Nat)) (r : m*D.d % D.n < D.d) :
    D.gap (x+t) lo m = min (min (t + D.d) (D.n - t - D.d))
      (min (D.n + t - (m*D.d % D.n : Nat)) ((m*D.d % D.n : Nat) - t)) := by
  have := D.room
  have := D.pos
  have s := D.mod_split m
  unfold gap
  rw [nrm_eq (z := x + t - (lo - D.d)) (k := 0) (r := t + D.d)
    (by omega) (by omega) (by omega),
    nrm_eq (z := x + t - (lo + m*D.d)) (k := -(m*D.d/D.n : Nat) - 1)
    (r := D.n + t - (m*D.d % D.n : Nat))
    (by rw [Int.mul_sub,Int.mul_neg]; omega) (by omega) (by omega)]
  omega

/-- Clicks in the right direction lead straight to the next bay. -/
theorem ahead (co : Nat.gcd D.n D.d = 1) {m : Nat} {lo x : Int} (pos : 0 < m) (lt : m < D.n)
    (s : D.Stand m lo x) {t : Nat} (ht : t ≤ D.hop m) : D.gap (x+t) lo m = D.hop m - t := by
  have := D.room
  have r := mod_pos co pos lt
  have r' := Nat.mod_lt (m*D.d) D.npos
  unfold hop at ht ⊢
  rcases s with ⟨a,b⟩ | ⟨a,b⟩
  · rw [ahead_top b (by omega) (by omega) (by omega) r]; omega
  · rw [ahead_low b (by omega) (by omega) a]; omega

/-- A click in the wrong direction does not help, except at the very first step. -/
theorem behind (co : Nat.gcd D.n D.d = 1) {m : Nat} {lo x : Int} (pos : 1 < m) (lt : m < D.n)
    (s : D.Stand m lo x) : D.hop m ≤ D.gap (x + -1) lo m := by
  have := D.room
  have r := mod_pos co (by omega) lt
  have r' := Nat.mod_lt (m*D.d) D.npos
  have ne : m*D.d % D.n ≠ D.d := by
    intro e
    have := mod_inj co lt (j := 1) (by omega) (by
      rw [e,Nat.one_mul,Nat.mod_eq_of_lt (by omega)])
    omega
  unfold hop
  rcases s with ⟨a,b⟩ | ⟨a,b⟩
  · rw [ahead_top b (by omega) (by omega) (by omega) r]; omega
  · rw [ahead_low b (by omega) (by omega) a]; omega

theorem near_high {lo y : Int} {m : Nat} (pos : 0 < m) (h : D.site y = D.site (lo + m*D.d)) :
    D.Row lo m (D.under .L (D.site y)) := by
  obtain ⟨t,rfl⟩ : ∃ t, m = t+1 := ⟨m-1,by omega⟩
  refine ⟨t,by omega,?_⟩
  rw [under,site_add,site_eq]
  rw [site_eq] at h
  have a : y + D.reach .L - (lo + (t : Int)*D.d) = y - (lo + ((t+1 : Nat) : Int)*D.d) := by
    rw [Int.ofNat_succ,Int.add_mul]; simp only [reach]; omega
  rwa [a]

theorem near_low {lo y : Int} {m : Nat} (pos : 0 < m) (h : D.site y = D.site (lo - D.d)) :
    D.Row lo m (D.under .R (D.site y)) := by
  refine ⟨0,pos,?_⟩
  rw [under,site_add,site_eq]
  rw [site_eq] at h
  have a : y + D.reach .R - (lo + ((0 : Nat) : Int)*D.d) = y - (lo - D.d) := by
    simp only [reach]; simp; omega
  rwa [a]

/-- The two next bays are the same exactly when only one bay is left. -/
theorem same_end (co : Nat.gcd D.n D.d = 1) {lo : Int} {m : Nat} (lt : m < D.n) :
    D.site (lo + m*D.d) = D.site (lo - D.d) ↔ m+1 = D.n := by
  have a : lo + (m : Int)*D.d - (lo - D.d) = ((m+1)*D.d : Nat) := by
    rw [Nat.succ_mul,Int.ofNat_add,Int.ofNat_mul]; omega
  rw [site_eq,a,Int.ofNat_dvd]
  constructor
  · intro h
    have h := Nat.dvd_gcd (Nat.dvd_mul_left D.n (m+1)) h
    rw [Nat.gcd_mul_left,co,Nat.mul_one] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  · intro h; exact ⟨D.d,by rw [h]⟩

theorem row_new_low (co : Nat.gcd D.n D.d = 1) {lo : Int} {m : Nat} (lt : m < D.n) :
    ¬ D.Row lo m (D.site (lo - D.d)) := by
  intro ⟨u,hu,e⟩
  have := (same_end co (by omega)).1 e.symm
  omega

/-- What happens at the next bay: it joins the row, the wing that leads into the row is forced
unless it is the last bay, and the key again stands at the end that was gathered last. -/
theorem landing (co : Nat.gcd D.n D.d = 1) {m : Nat} {lo x : Int} (pos : 0 < m) (lt : m < D.n)
    (s : D.Stand m lo x) : ∃ lo', (∀ v, D.Row lo' (m+1) v ↔ v = D.site (x + D.hop m) ∨ D.Row lo m v) ∧
      ¬ D.Row lo m (D.site (x + D.hop m)) ∧
      (∀ w, D.Row lo m (D.under w (D.site (x + D.hop m))) ↔ (m+1 < D.n → w = D.inward (m+1))) ∧
      (m+1 < D.n → D.Stand (m+1) lo' (x + D.hop m)) := by
  have := D.room
  have r := mod_pos co pos lt
  have r' := Nat.mod_lt (m*D.d) D.npos
  have nx := next_mod (D := D) m
  have sp := D.mod_split m
  generalize hy : x + D.hop m = y
  have high : D.site y = D.site (lo + m*D.d) → (m+1 < D.n → D.d ≤ (m+1)*D.d % D.n) →
      ∃ lo', (∀ v, D.Row lo' (m+1) v ↔ v = D.site y ∨ D.Row lo m v) ∧
      ¬ D.Row lo m (D.site y) ∧
      (∀ w, D.Row lo m (D.under w (D.site y)) ↔ (m+1 < D.n → w = D.inward (m+1))) ∧
      (m+1 < D.n → D.Stand (m+1) lo' y) := by
    intro h top
    refine ⟨y - m*D.d,row_high h rfl,by rw [h]; exact row_new co lt,fun w => ?_,fun l => ?_⟩
    · constructor
      · intro n l
        rw [inward,if_pos (top l)]
        rcases edge (by rw [h]; exact row_new co lt) n with ⟨_,e⟩ | ⟨e,_⟩
        · have := (same_end co lt).1 (h.symm.trans e); omega
        · exact e
      · intro f
        by_cases l : m+1 < D.n
        · rw [f l,inward,if_pos (top l)]; exact near_high pos h
        · cases w with
          | L => exact near_high pos h
          | R => exact near_low pos (h.trans ((same_end co lt).2 (by omega)))
    · left
      refine ⟨top l,?_⟩
      rw [Int.ofNat_succ,Int.add_mul]; omega
  rcases s with ⟨a,b⟩ | ⟨a,b⟩
  · by_cases c : m*D.d % D.n ≤ D.n - D.d
    · refine high ?_ ?_
      · have : D.hop m = D.d := by unfold hop; omega
        congr 1; omega
      · intro l
        have := mod_pos co (Nat.succ_pos m) l
        rw [nx] at this ⊢
        split at this <;> rename_i q
        · rw [if_pos q]; omega
        · omega
    · have hp : D.hop m = D.n - m*D.d % D.n := by unfold hop; omega
      have h : D.site y = D.site (lo - D.d) :=
        site_shift ((m*D.d/D.n : Nat)+1) (by rw [Int.mul_add]; omega)
      have low : (m+1)*D.d % D.n < D.d := by rw [nx]; split <;> omega
      refine ⟨y,row_low h,by rw [h]; exact row_new_low co lt,fun w => ?_,
        fun _ => .inr ⟨low,rfl⟩⟩
      constructor
      · intro n _
        rw [inward,if_neg (by omega)]
        rcases edge (by rw [h]; exact row_new_low co lt) n with ⟨e,_⟩ | ⟨_,e⟩
        · exact e
        · have := (same_end co lt).1 (e.symm.trans h); omega
      · intro f
        by_cases l : m+1 < D.n
        · rw [f l,inward,if_neg (by omega)]; exact near_low pos h
        · cases w with
          | L => exact near_high pos (h.trans ((same_end co lt).2 (by omega)).symm)
          | R => exact near_low pos h
  · refine high ?_ ?_
    · have : D.hop m = m*D.d % D.n := by unfold hop; omega
      exact site_shift (-(m*D.d/D.n : Nat)) (by rw [Int.mul_neg]; omega)
    · intro _
      rw [nx]; split <;> omega

/-! ## Programs with the fewest tips, read backwards -/

/-- Read a program backwards. `L v` counts the tips at bay `v` that have been read, with `h` at home
from the start. Every tip leads to a bay with more tips read, and in the end all bays have `h`. -/
def Tidy (D : Dial) (h : Nat) : Fin D.n → (Fin D.n → Nat) → List Act → Prop
  | _, L, [] => ∀ v, L v = h
  | p, L, .cw :: R => D.Tidy h (D.site (p.val - 1)) L R
  | p, L, .ccw :: R => D.Tidy h (D.site (p.val + 1)) L R
  | p, L, .tip w :: R => L p < L (D.under w p) ∧ D.Tidy h p (fun v => if v = p then L v + 1 else L v) R

theorem Grown.mono (R : List Act) : ∀ {p : Fin D.n} {G G' : Fin D.n → Prop}, (∀ v, G v → G' v) →
    D.Grown p G R → D.Grown p G' R := by
  induction R with
  | nil => intro p G G' i g v; exact i v (g v)
  | cons a R ih =>
    intro p G G' i g
    cases a with
    | cw => exact ih i g
    | ccw => exact ih i g
    | tip w => exact ih (fun v h => h.imp (i v) fun h => ⟨h.1,i _ h.2⟩) g

/-- Each layer of tips gathers all bays on its own. -/
theorem Tidy.grown {h j : Nat} (le : j ≤ h) (R : List Act) : ∀ {p : Fin D.n} {L : Fin D.n → Nat},
    D.Tidy h p L R → D.Grown p (fun v => j ≤ L v) R := by
  induction R with
  | nil => intro p L t v; show j ≤ L v; rw [t v]; exact le
  | cons a R ih =>
    intro p L t
    cases a with
    | cw => exact ih (p := D.site (p.val - 1)) t
    | ccw => exact ih (p := D.site (p.val + 1)) t
    | tip w =>
      refine Grown.mono R (fun v hv => ?_) (ih t.2)
      have := t.1
      split at hv
      · next e => subst e; exact .inr ⟨rfl,by omega⟩
      · exact .inl hv

theorem replicate_step {α : Type} (a : α) (l : List α) : ∀ i,
    List.replicate i a ++ a :: l = List.replicate (i+1) a ++ l
  | 0 => rfl
  | i+1 => by
    rw [List.replicate_succ,List.cons_append,replicate_step a l i]; rfl

theorem tidy_ccw {h : Nat} {x : Int} {L : Fin D.n → Nat} {R : List Act} (t : Nat) :
    D.Tidy h (D.site x) L (List.replicate t .ccw ++ R) ↔ D.Tidy h (D.site (x+t)) L R := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have : D.Tidy h (D.site x) L (List.replicate (t+1) .ccw ++ R) ↔
        D.Tidy h (D.site ((D.site x).val + 1)) L (List.replicate t .ccw ++ R) := Iff.rfl
    rw [this,site_add,ih,show x + 1 + (t : Int) = x + (t+1 : Nat) by omega]

/-- All tips of the bays in the row have been read, and none of the others. -/
def Full (D : Dial) (h : Nat) (L : Fin D.n → Nat) (lo : Int) (m : Nat) : Prop :=
  ∀ v, (D.Row lo m v → L v = h) ∧ (¬ D.Row lo m v → L v = 0)

theorem clickCount_append (s t : List Act) : clickCount (s ++ t) = clickCount s + clickCount t := by
  simp [clickCount]

theorem clickCount_tips (ws : List Wing) : clickCount (ws.map .tip) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons,clickCount_cons,ih]; rfl

theorem clickCount_ccw (t : Nat) : clickCount (List.replicate t .ccw) = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ,clickCount_cons,ih]; rfl

/-- At the lowest price the key goes straight to the next bay. -/
theorem clicks_forced (co : Nat.gcd D.n D.d = 1) {h m : Nat} {lo x : Int} {L : Fin D.n → Nat}
    {R : List Act} (hpos : 0 < h) (pos : 0 < m) (lt : m < D.n) (s : D.Stand m lo x)
    (f : D.Full h L lo m) (t : D.Tidy h (D.site x) L R)
    (c : clickCount R + D.paid m = D.paid D.n) (first : m = 1 → ∃ R', R = .ccw :: R') :
    ∀ i, i ≤ D.hop m → ∃ R', R = List.replicate i .ccw ++ R' ∧
      D.Tidy h (D.site (x+i)) L R' ∧ clickCount R' + i + D.paid m = D.paid D.n := by
  have sub : ∀ v, 1 ≤ L v → D.Row lo m v := by
    intro v hv
    apply Classical.byContradiction
    intro out
    have := (f v).2 out; omega
  intro i
  induction i with
  | zero => intro _; exact ⟨R,by simp,by simpa using t,c⟩
  | succ i ih =>
    intro hi
    obtain ⟨R1,e1,t1,c1⟩ := ih (by omega)
    have g := ahead co pos lt s (t := i) (by omega)
    cases R1 with
    | nil =>
      have a := t1 (D.site (lo + m*D.d))
      have := (f _).2 (row_new co lt)
      omega
    | cons a R1 =>
      cases a with
      | ccw =>
        refine ⟨R1,?_,?_,?_⟩
        · rw [e1,replicate_step]
        · have t1 : D.Tidy h (D.site ((D.site (x+i)).val + 1)) L R1 := t1
          rw [site_add] at t1
          rwa [show x + ((i+1 : Nat) : Int) = x + i + 1 by omega]
        · rw [clickCount_cons] at c1
          simp only [isTip] at c1; simp at c1; omega
      | cw =>
        exfalso
        have t1 : D.Tidy h (D.site ((D.site (x+i)).val - 1)) L R1 := t1
        rw [Int.sub_eq_add_neg,site_add] at t1
        have p := price co R1 _ _ lo m lt sub (t1.grown (j := 1) hpos)
        rw [clickCount_cons] at c1
        simp only [isTip] at c1; simp at c1
        rw [paid] at p
        by_cases z : i = 0
        · subst z
          by_cases one : m = 1
          · obtain ⟨R',e⟩ := first one
            rw [e] at e1; simp at e1
          · have b := behind co (by omega) lt s
            rw [show x + ((0 : Nat) : Int) + -1 = x + -1 by omega] at p
            omega
        · have b := ahead co pos lt s (t := i-1) (by omega)
          rw [show x + ((i-1 : Nat) : Int) = x + i + -1 by omega] at b
          omega
      | tip w =>
        exfalso
        have l := t1.1
        have near := sub (D.under w (D.site (x+i))) (by omega)
        have out : ¬ D.Row lo m (D.site (x+i)) := by
          intro r
          have := (f _).1 r
          have := (f _).1 near
          omega
        have n1 := nrm_nonneg (D := D) (x + i - (lo - D.d))
        have n2 := nrm_nonneg (D := D) (x + i - (lo + m*D.d))
        have : D.gap (x+i) lo m = 0 := by
          unfold gap
          rcases edge out near with ⟨_,e⟩ | ⟨_,e⟩ <;> have := nrm_zero e <;> omega
        omega

/-- At the next bay all `h` tips follow at once. -/
theorem tips_forced (co : Nat.gcd D.n D.d = 1) {h m : Nat} {lo y : Int} {L : Fin D.n → Nat}
    {R : List Act} (lt : m < D.n) (f : D.Full h L lo m) (out : ¬ D.Row lo m (D.site y))
    (into : ∀ w, D.Row lo m (D.under w (D.site y)) ↔ (m+1 < D.n → w = D.inward (m+1)))
    (t : D.Tidy h (D.site y) L R) (c : clickCount R + D.paid (m+1) = D.paid D.n) :
    ∀ i, i ≤ h → ∃ (ws : List Wing) (R' : List Act), R = ws.map .tip ++ R' ∧ ws.length = i ∧
      (m+1 < D.n → ∀ w ∈ ws, w = D.inward (m+1)) ∧
      D.Tidy h (D.site y) (fun v => if v = D.site y then i else L v) R' ∧
      clickCount R' = clickCount R := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨[],R,rfl,rfl,by simp,?_,rfl⟩
    have : (fun v => if v = D.site y then 0 else L v) = L := by
      funext v; split
      · next e => rw [e,(f _).2 out]
      · rfl
    rwa [this]
  | succ i ih =>
    intro hi
    obtain ⟨ws,R1,e1,len,forced,t1,c1⟩ := ih (by omega)
    have sub : ∀ v, h ≤ (if v = D.site y then i else L v) → D.Row lo m v := by
      intro v hv
      apply Classical.byContradiction
      intro o
      split at hv
      · omega
      · have := (f v).2 o; omega
    have stop : ∀ (R' : List Act) (z : Int), clickCount R' + 1 = clickCount R1 →
        D.Tidy h (D.site z) (fun v => if v = D.site y then i else L v) R' → False := by
      intro R' z cc tt
      have p := price co R' z _ lo m lt sub (tt.grown (Nat.le_refl h))
      have := gap_nonneg (D := D) z lo m
      omega
    cases R1 with
    | nil =>
      have := t1 (D.site y)
      dsimp only at this
      rw [if_pos rfl] at this; omega
    | cons a R1 =>
      cases a with
      | cw =>
        exact (stop R1 (y + -1) (by rw [clickCount_cons]; rfl) (by
          have t1 : D.Tidy h (D.site ((D.site y).val - 1)) _ R1 := t1
          rwa [Int.sub_eq_add_neg,site_add] at t1)).elim
      | ccw =>
        exact (stop R1 (y+1) (by rw [clickCount_cons]; rfl) (by
          have t1 : D.Tidy h (D.site ((D.site y).val + 1)) _ R1 := t1
          rwa [site_add] at t1)).elim
      | tip w =>
        have l := t1.1
        dsimp only at l
        rw [if_pos rfl,if_neg (under_ne w _).symm] at l
        have near : D.Row lo m (D.under w (D.site y)) := by
          apply Classical.byContradiction
          intro o
          have := (f _).2 o; omega
        refine ⟨ws ++ [w],R1,?_,by simp [len],?_,?_,?_⟩
        · rw [e1]; simp
        · intro l v hv
          rcases List.mem_append.1 hv with hv | hv
          · exact forced l v hv
          · rw [List.mem_singleton.1 hv]; exact (into w).1 near l
        · have t2 := t1.2
          have : (fun v => if v = D.site y then (if v = D.site y then i else L v) + 1
              else if v = D.site y then i else L v) = fun v => if v = D.site y then i+1 else L v := by
            funext v; split <;> rfl
          rwa [this] at t2
        · rw [← c1,clickCount_cons]; rfl

theorem full_next {h m : Nat} {lo lo' y : Int} {L : Fin D.n → Nat} (f : D.Full h L lo m)
    (row : ∀ v, D.Row lo' (m+1) v ↔ v = D.site y ∨ D.Row lo m v) :
    D.Full h (fun v => if v = D.site y then h else L v) lo' (m+1) := by
  intro v
  rw [row]
  constructor
  · intro o
    dsimp only
    split
    · rfl
    · next e => exact (f v).1 (o.resolve_left e)
  · intro o
    dsimp only
    rw [if_neg fun e => o (.inl e)]
    exact (f v).2 fun r => o (.inr r)

/-- Tips that lead into the row may be read one after the other. -/
theorem tips_allowed {h : Nat} {y : Int} {L : Fin D.n → Nat} {R : List Act} (ws : List Wing)
    (up : ∀ w ∈ ws, L (D.under w (D.site y)) = h) :
    ∀ i, ws.length + i = h → D.Tidy h (D.site y) (fun v => if v = D.site y then h else L v) R →
      D.Tidy h (D.site y) (fun v => if v = D.site y then i else L v) (ws.map .tip ++ R) := by
  induction ws with
  | nil => intro i e t; simp at e; subst e; exact t
  | cons w ws ih =>
    intro i e t
    simp only [List.length_cons] at e
    refine ⟨?_,?_⟩
    · dsimp only
      rw [if_pos rfl,if_neg (under_ne w _).symm,up w (by simp)]; omega
    · have : (fun v => if v = D.site y then (if v = D.site y then i else L v) + 1
          else if v = D.site y then i else L v) = fun v => if v = D.site y then i+1 else L v := by
        funext v; split <;> rfl
      rw [this]
      exact ih (fun w hw => up w (by simp [hw])) (i+1) (by omega) t

end Dial

namespace Dial
variable {D : Dial}

/-! ## The shortest programs -/

/-- The rest of the program once all but `m+1` bays are empty: `h` tips towards the row, then
anticlockwise to the next pile, and so on. -/
def route (D : Dial) (h : Nat) : Nat → List Act
  | 0 => []
  | m+1 => List.replicate h (.tip (D.inward (m+2))) ++
      (List.replicate (D.hop (m+1)) .ccw ++ D.route h m)

/-- A whole program. The wings of the first tips are free, everything else is fixed. -/
def whole (D : Dial) (ws : List Wing) : List Act :=
  ws.map .tip ++ (List.replicate (D.hop (D.n-1)) .ccw ++ D.route ws.length (D.n-2))

/-- The bays `lo, lo+d, ...` are all bays. -/
theorem row_all (co : Nat.gcd D.n D.d = 1) (lo : Int) (v : Fin D.n) : D.Row lo D.n v := by
  obtain ⟨u,hu,e⟩ := span_all co (D.site (v.val - lo))
  refine ⟨u,hu,?_⟩
  rw [site_eq] at e
  rw [← site_val v,site_eq]
  have a : (v.val : Int) - lo - (u*D.d : Nat) = v.val - (lo + u*D.d) := by
    rw [Int.ofNat_mul]; omega
  rwa [a] at e

/-- One step of a cheapest program, read backwards. -/
theorem stage (co : Nat.gcd D.n D.d = 1) {h m : Nat} {lo x : Int} {L : Fin D.n → Nat}
    {R : List Act} (hpos : 0 < h) (pos : 0 < m) (lt : m < D.n) (s : D.Stand m lo x)
    (f : D.Full h L lo m) (t : D.Tidy h (D.site x) L R)
    (c : clickCount R + D.paid m = D.paid D.n) (first : m = 1 → ∃ R', R = .ccw :: R') :
    ∃ (ws : List Wing) (R' : List Act),
      R = List.replicate (D.hop m) .ccw ++ (ws.map .tip ++ R') ∧ ws.length = h ∧
      (m+1 < D.n → ∀ w ∈ ws, w = D.inward (m+1)) ∧ (m+1 = D.n → R' = []) ∧
      (m+1 < D.n → ∃ L' lo' x', D.Full h L' lo' (m+1) ∧ D.Stand (m+1) lo' x' ∧
        D.Tidy h (D.site x') L' R' ∧ clickCount R' + D.paid (m+1) = D.paid D.n) := by
  obtain ⟨R1,e1,t1,c1⟩ := clicks_forced co hpos pos lt s f t c first _ (Nat.le_refl _)
  obtain ⟨lo',row,out,into,st⟩ := landing co pos lt s
  have c1' : clickCount R1 + D.paid (m+1) = D.paid D.n := by rw [paid]; omega
  obtain ⟨ws,R2,e2,len,forced,t2,c2⟩ := tips_forced co lt f out into t1 c1' h (Nat.le_refl _)
  have f' := full_next f row
  refine ⟨ws,R2,by rw [e1,e2],len,forced,fun full => ?_,fun l =>
    ⟨_,lo',_,f',st l,t2,by rw [c2]; exact c1'⟩⟩
  have all : ∀ v, (if v = D.site (x + D.hop m) then h else L v) = h := by
    intro v
    refine (f' v).1 ?_
    rw [full]; exact row_all co _ v
  have zero : clickCount R2 = 0 := by rw [full] at c1'; omega
  cases R2 with
  | nil => rfl
  | cons a R2 =>
    rw [clickCount_cons] at zero
    cases a with
    | cw => simp [isTip] at zero
    | ccw => simp [isTip] at zero
    | tip w =>
      have := t2.1
      dsimp only at this
      rw [all,all] at this; omega

/-- The same step in the other direction. -/
theorem stage_back (co : Nat.gcd D.n D.d = 1) {h m : Nat} {lo x : Int} {L : Fin D.n → Nat}
    {R : List Act} {ws : List Wing} (pos : 0 < m) (lt : m < D.n) (s : D.Stand m lo x)
    (f : D.Full h L lo m) (len : ws.length = h)
    (forced : m+1 < D.n → ∀ w ∈ ws, w = D.inward (m+1)) (last : m+1 = D.n → R = [])
    (rest : m+1 < D.n → ∀ L' lo' x', D.Full h L' lo' (m+1) → D.Stand (m+1) lo' x' →
      D.Tidy h (D.site x') L' R) :
    D.Tidy h (D.site x) L (List.replicate (D.hop m) .ccw ++ (ws.map .tip ++ R)) := by
  obtain ⟨lo',row,out,into,st⟩ := landing co pos lt s
  rw [tidy_ccw]
  have f' := full_next f row
  have t := tips_allowed (D := D) (h := h) (y := x + D.hop m) (L := L) (R := R) ws (by
    intro w hw
    exact (f _).1 ((into w).2 fun l => forced l w hw)) 0 (by omega) (by
    by_cases l : m+1 < D.n
    · exact rest l _ _ _ f' (st l)
    · rw [last (by omega)]
      intro v
      refine (f' v).1 ?_
      rw [show m+1 = D.n by omega]; exact row_all co _ v)
  have : (fun v => if v = D.site (x + D.hop m) then 0 else L v) = L := by
    funext v; split
    · next e => rw [e,(f _).2 out]
    · rfl
  rwa [this] at t

/-- Before anything is read, home counts as full. -/
def blank (D : Dial) (h : Nat) : Fin D.n → Nat := fun v => if v = D.home then h else 0

theorem blank_full (h : Nat) : D.Full h (D.blank h) 0 1 := by
  have row : ∀ v, D.Row 0 1 v ↔ v = D.home := by
    intro v
    constructor
    · intro ⟨u,hu,e⟩
      have : u = 0 := by omega
      subst this; rw [e]; exact congrArg D.site (by simp)
    · intro e; exact ⟨0,by omega,by rw [e]; exact congrArg D.site (by simp)⟩
  intro v
  rw [row]
  exact ⟨fun e => if_pos e,fun e => if_neg e⟩

theorem blank_stand : D.Stand 1 0 0 := by
  have := D.room
  left
  rw [Nat.one_mul,Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.le_refl _,by omega⟩

theorem route_back (h m : Nat) : (D.route h (m+1)).reverse = (D.route h m).reverse ++
    (List.replicate (D.hop (m+1)) .ccw ++ List.replicate h (.tip (D.inward (m+2)))) := by
  rw [route,List.reverse_append,List.reverse_append,List.reverse_replicate,List.reverse_replicate,
    List.append_assoc]

theorem whole_back (ws : List Wing) : (D.whole ws).reverse =
    (D.route ws.length (D.n-2)).reverse ++
      (List.replicate (D.hop (D.n-1)) .ccw ++ ws.reverse.map .tip) := by
  rw [whole,List.reverse_append,List.reverse_append,List.reverse_replicate,List.map_reverse,
    List.append_assoc]

/-- A cheapest program that starts backwards with an anticlockwise click is one of ours. -/
theorem whole_only (co : Nat.gcd D.n D.d = 1) {h : Nat} {R : List Act} (hpos : 0 < h)
    (t : D.Tidy h D.home (D.blank h) (.ccw :: R))
    (c : clickCount (.ccw :: R) = D.paid D.n) :
    ∃ ws : List Wing, ws.length = h ∧ .ccw :: R = (D.whole ws).reverse := by
  have room := D.room
  have pos := D.pos
  have one : D.paid 1 = 0 := by simp [paid,hop]
  generalize hS : Act.ccw :: R = S at t c ⊢
  have go : ∀ m, m+1 < D.n → ∃ R' L lo x, S = (D.route h m).reverse ++ R' ∧
      D.Full h L lo (m+1) ∧ D.Stand (m+1) lo x ∧ D.Tidy h (D.site x) L R' ∧
      clickCount R' + D.paid (m+1) = D.paid D.n ∧ (m+1 = 1 → ∃ Q, R' = .ccw :: Q) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨S,_,0,0,rfl,blank_full h,blank_stand,t,by rw [one]; exact c,fun _ => ⟨R,hS.symm⟩⟩
    | succ m ih =>
      intro lt
      obtain ⟨R1,L,lo,x,e,f,s,t1,c1,first⟩ := ih (by omega)
      obtain ⟨ws,R2,e2,len,forced,_,more⟩ := stage co hpos (by omega) (by omega) s f t1 c1 first
      obtain ⟨L',lo',x',f',s',t',c'⟩ := more lt
      refine ⟨R2,L',lo',x',?_,f',s',t',c',by omega⟩
      have : ws.map Act.tip = List.replicate h (.tip (D.inward (m+2))) := by
        rw [List.eq_replicate]
        refine ⟨by simpa using len,fun a ha => ?_⟩
        obtain ⟨w,hw,rfl⟩ := List.mem_map.1 ha
        rw [forced lt w hw]
      rw [e,e2,this,route_back]
      simp only [List.append_assoc]
  obtain ⟨R1,L,lo,x,e,f,s,t1,c1,first⟩ := go (D.n-2) (by omega)
  obtain ⟨ws,R2,e2,len,_,done,_⟩ := stage co hpos (by omega) (by omega) s f t1 c1 first
  rw [done (by omega),List.append_nil,show D.n-2+1 = D.n-1 by omega] at e2
  refine ⟨ws.reverse,by simpa using len,?_⟩
  rw [whole_back,List.length_reverse,len,List.reverse_reverse,e,e2]

/-- Our programs pass the test. -/
theorem whole_tidy (co : Nat.gcd D.n D.d = 1) {h : Nat} {ws : List Wing} (len : ws.length = h) :
    D.Tidy h D.home (D.blank h) (D.whole ws).reverse := by
  have room := D.room
  have pos := D.pos
  have go : ∀ m, m+1 < D.n → ∀ R, (∀ L lo x, D.Full h L lo (m+1) → D.Stand (m+1) lo x →
      D.Tidy h (D.site x) L R) → D.Tidy h D.home (D.blank h) ((D.route h m).reverse ++ R) := by
    intro m
    induction m with
    | zero => intro _ R r; exact r _ 0 0 (blank_full h) blank_stand
    | succ m ih =>
      intro lt R r
      rw [route_back,List.append_assoc,List.append_assoc]
      refine ih (by omega) _ fun L lo x f s => ?_
      have := stage_back co (ws := List.replicate h (D.inward (m+2))) (R := R) (by omega)
        (by omega) s f (by simp) (fun _ w hw => List.eq_of_mem_replicate hw) (by omega)
        (fun _ => r)
      rwa [List.map_replicate] at this
  rw [whole_back,len]
  refine go (D.n-2) (by omega) _ fun L lo x f s => ?_
  have := stage_back co (ws := ws.reverse) (R := []) (by omega) (by omega) s f
    (by simpa using len) (by omega) (fun _ => rfl) (by omega)
  rwa [List.append_nil,show D.n-2+1 = D.n-1 by omega] at this

theorem tipCount_append (s t : List Act) : tipCount (s ++ t) = tipCount s + tipCount t := by
  simp [tipCount]

theorem route_counts (h m : Nat) :
    clickCount (D.route h m) = D.paid (m+1) ∧ tipCount (D.route h m) = h*m := by
  induction m with
  | zero => exact ⟨by simp [paid,hop,route,clickCount],rfl⟩
  | succ m ih =>
    have a : clickCount (List.replicate h (.tip (D.inward (m+2)))) = 0 := by
      have := clickCount_tips (List.replicate h (D.inward (m+2)))
      rwa [List.map_replicate] at this
    have b := clicks_tips (List.replicate h (.tip (D.inward (m+2))))
    have c := clicks_tips (List.replicate (D.hop (m+1)) .ccw)
    rw [List.length_replicate] at b c
    rw [clickCount_ccw] at c
    rw [route,clickCount_append,clickCount_append,tipCount_append,tipCount_append,ih.1,ih.2,a,
      clickCount_ccw,Nat.mul_succ]
    show _ = D.paid (m+1) + D.hop (m+1) ∧ _
    omega

/-- The bill of our programs. -/
theorem whole_counts (co : Nat.gcd D.n D.d = 1) (ws : List Wing) :
    clickCount (D.whole ws) = D.d*(D.n-D.d) ∧ tipCount (D.whole ws) = ws.length*(D.n-1) := by
  have := D.room
  have := D.pos
  have ⟨a,b⟩ := route_counts (D := D) ws.length (D.n-2)
  have p := clicks_tips (ws.map .tip)
  have c := clicks_tips (List.replicate (D.hop (D.n-1)) .ccw)
  rw [List.length_replicate,clickCount_ccw] at c
  rw [List.length_map,clickCount_tips] at p
  rw [← paid_all co,whole,clickCount_append,clickCount_append,tipCount_append,tipCount_append,a,b,
    clickCount_tips,clickCount_ccw]
  have e : D.paid D.n = D.paid (D.n-2+1) + D.hop (D.n-1) := by
    have : D.n = D.n-2+1+1 := by omega
    conv => lhs; rw [this]
    rw [paid,show D.n-2+1 = D.n-1 by omega]
  have g : ws.length*(D.n-1) = ws.length*(D.n-2) + ws.length := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

theorem whole_ccw (ws : List Wing) : ∀ a ∈ D.whole ws, a ≠ .cw := by
  have r : ∀ h m, ∀ a ∈ D.route h m, a ≠ .cw := by
    intro h m
    induction m with
    | zero => intro a ha; simp [route] at ha
    | succ m ih =>
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rw [List.eq_of_mem_replicate ha]; simp
      · rcases List.mem_append.1 ha with ha | ha
        · rw [List.eq_of_mem_replicate ha]; simp
        · exact ih a ha
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨w,_,rfl⟩ := List.mem_map.1 ha; simp
  · rcases List.mem_append.1 ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; simp
    · exact r _ _ a ha

/-! ## The backward test is the omission test -/

theorem layered_suffix {V : Type} [DecidableEq V] {home : V} {B : List (V × V)} :
    ∀ A : List (V × V), Layered home (A ++ B) → Layered home B
  | [], h => h
  | _ :: A, h => layered_suffix A h.2.2

theorem layered_zero {V : Type} [DecidableEq V] {home : V} : ∀ {A : List (V × V)},
    Layered home A → turns home A = 0
  | [], _ => rfl
  | m :: A, h => by rw [turns_cons,if_neg h.1,layered_zero h.2.2]

theorem back_click (q : Fin D.n) : D.site ((D.site (q.val + 1)).val - 1) = q ∧
    D.site ((D.site (q.val - 1)).val + 1) = q := by
  constructor
  · rw [Int.sub_eq_add_neg,site_add,show (q.val : Int) + 1 + -1 = q.val by omega,site_val]
  · rw [site_add,show (q.val : Int) - 1 + 1 = q.val by omega,site_val]

theorem tidy_layered {h : Nat} (R : List Act) : ∀ (p : Fin D.n) (T : List (Fin D.n × Fin D.n)),
    Layered D.home T → (∀ v, v ≠ D.home → turns v T ≤ h) →
    ((Layered D.home (D.trail p R.reverse ++ T) ∧
        ∀ v, v ≠ D.home → turns v (D.trail p R.reverse ++ T) = h) ↔
      D.Tidy h (D.endAim p R.reverse) (fun v => if v = D.home then h else turns v T) R) := by
  induction R with
  | nil =>
    intro p T l _
    constructor
    · intro ⟨_,c⟩ v
      dsimp only
      split
      · rfl
      · next ne => exact c v ne
    · intro t
      refine ⟨l,fun v ne => ?_⟩
      have := t v
      dsimp only at this
      rwa [if_neg ne] at this
  | cons a R ih =>
    intro p T l b
    rw [List.reverse_cons,trail_append,endAim_append]
    cases a with
    | cw =>
      have := ih p T l b
      have e : D.trail (D.endAim p R.reverse) [.cw] = [] := rfl
      rw [e,List.append_nil,this]
      show _ ↔ D.Tidy h (D.site ((D.site _).val - 1)) _ R
      rw [(back_click _).1]
    | ccw =>
      have := ih p T l b
      have e : D.trail (D.endAim p R.reverse) [.ccw] = [] := rfl
      rw [e,List.append_nil,this]
      show _ ↔ D.Tidy h (D.site ((D.site _).val + 1)) _ R
      rw [(back_click _).2]
    | tip w =>
      generalize hq : D.endAim p R.reverse = q
      have e : D.trail q [.tip w] = [(q,D.under w q)] := rfl
      have e' : D.endAim q [.tip w] = q := rfl
      rw [e,e',List.append_assoc,List.singleton_append]
      have ne := under_ne w q
      have same : q ≠ D.home → (fun v => if v = q then (if v = D.home then h else turns v T) + 1
          else if v = D.home then h else turns v T) =
          fun v => if v = D.home then h else turns v ((q,D.under w q) :: T) := by
        intro nq
        funext v
        rw [turns_cons]
        by_cases e : v = q
        · subst e; rw [if_pos rfl,if_neg nq,if_neg nq,if_pos rfl]
        · rw [if_neg e,if_neg (show ¬ (q,D.under w q).1 = v from fun e' => e e'.symm)]; rfl
      constructor
      · intro ⟨l',c⟩
        have l1 := layered_suffix _ l'
        have nq : q ≠ D.home := l1.1
        have cq := c q nq
        rw [turns_append,turns_cons,if_pos rfl] at cq
        have b' : ∀ v, v ≠ D.home → turns v ((q,D.under w q) :: T) ≤ h := by
          intro v nv
          have := c v nv
          rw [turns_append] at this; omega
        have t := (ih p _ l1 b').1 ⟨l',c⟩
        rw [hq] at t
        refine ⟨?_,by rw [same nq]; exact t⟩
        dsimp only
        rw [if_neg nq]
        split
        · omega
        · next nu => exact l1.2.1.resolve_left nu
      · intro t
        have up := t.1
        dsimp only at up
        have nq : q ≠ D.home := by
          intro e
          rw [if_pos e] at up
          split at up
          · omega
          · next nu => have := b _ nu; omega
        rw [if_neg nq] at up
        have l1 : Layered D.home ((q,D.under w q) :: T) := by
          refine ⟨nq,?_,l⟩
          by_cases u : D.under w q = D.home
          · exact .inl u
          · rw [if_neg u] at up; exact .inr up
        have b' : ∀ v, v ≠ D.home → turns v ((q,D.under w q) :: T) ≤ h := by
          intro v nv
          rw [turns_cons]
          by_cases e : q = v
          · subst e
            rw [if_pos rfl]
            split at up
            · omega
            · next nu => have := b _ nu; omega
          · rw [if_neg e]; exact b v nv
        have t2 := t.2
        rw [same nq,← hq] at t2
        rw [hq] at t2
        have := (ih p _ l1 b').2 (by rw [hq]; exact t2)
        exact this

/-- A program with the fewest tips is reliable exactly when it passes the backward test. -/
theorem reliable_tidy {k : Nat} {p : Fin D.n} {s : List Act} :
    (D.Reliable k p s ∧ tipCount s = (k+1)*(D.n-1)) ↔
      D.endAim p s = D.home ∧ D.Tidy (k+1) D.home (D.blank (k+1)) s.reverse := by
  have tl := tidy_layered (D := D) (h := k+1) s.reverse p [] trivial (fun v _ => Nat.zero_le _)
  rw [List.reverse_reverse,List.append_nil] at tl
  have bl : (fun v => if v = D.home then k+1 else turns v []) = D.blank (k+1) := rfl
  rw [bl] at tl
  constructor
  · intro ⟨r,c⟩
    have ⟨e,S⟩ := reliable_iff.1 r
    have t := (least_tips bays_nodup bays_all (trail_no s p) S).2 (by
      rw [trail_length,bays_length]; exact c)
    refine ⟨e,?_⟩
    rw [e] at tl
    exact tl.1 ⟨(layered_iff (trail_no s p) t.1 t.2).1 S,t.2⟩
  · intro ⟨e,t⟩
    rw [e] at tl
    have ⟨l,c⟩ := tl.2 t
    have z := layered_zero l
    refine ⟨reliable_iff.2 ⟨e,(layered_iff (trail_no s p) z c).2 l⟩,?_⟩
    rw [← trail_length s p,← sum_turns bays_nodup bays_all]
    have a := sum_add (fun v => turns v (D.trail p s)) (fun v => if D.home = v then k+1 else 0) D.bays
    have b : (fun v => turns v (D.trail p s) + if D.home = v then k+1 else 0) = fun _ => k+1 := by
      funext v
      split
      · next h => rw [← h,z]; omega
      · next h => rw [c v fun h' => h h'.symm]
    have const : ∀ l : List (Fin D.n), sum (fun _ => k+1) l = (k+1)*l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => rw [sum,ih,List.length_cons,Nat.mul_succ]; omega
    rw [b,const,sum_one bays_nodup (bays_all _),bays_length] at a
    have : (k+1)*D.n = (k+1)*(D.n-1) + (k+1) := by
      have := D.npos
      rw [← Nat.mul_succ]; congr 1; omega
    omega

end Dial

/-! ## All shortest programs -/

/-- The mirror image of an action. -/
def mirror : Act → Act
  | .cw => .ccw
  | .ccw => .cw
  | .tip .L => .tip .R
  | .tip .R => .tip .L

theorem mirror_mirror (s : List Act) : (s.map mirror).map mirror = s := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id s]
  apply List.map_congr_left
  intro a _
  cases a with
  | tip w => cases w <;> rfl
  | _ => rfl

theorem tipCount_cons (a : Act) (s : List Act) :
    tipCount (a :: s) = tipCount s + if isTip a then 1 else 0 := by
  rw [tipCount,List.countP_cons]; rfl

theorem mirror_counts (s : List Act) :
    clickCount (s.map mirror) = clickCount s ∧ tipCount (s.map mirror) = tipCount s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    have : isTip (mirror a) = isTip a := by
      cases a with
      | tip w => cases w <;> rfl
      | _ => rfl
    rw [List.map_cons,Dial.clickCount_cons,Dial.clickCount_cons,tipCount_cons,tipCount_cons,
      ih.1,ih.2,this]
    exact ⟨rfl,rfl⟩

/-- All lists of `h` wings. -/
def wings : Nat → List (List Wing)
  | 0 => [[]]
  | h+1 => (wings h).map (Wing.L :: ·) ++ (wings h).map (Wing.R :: ·)

theorem wings_length : ∀ h, (wings h).length = 2^h
  | 0 => rfl
  | h+1 => by
    rw [wings,List.length_append,List.length_map,List.length_map,wings_length h,Nat.pow_succ]; omega

theorem wings_mem : ∀ h ws, ws ∈ wings h ↔ ws.length = h
  | 0, ws => by simp [wings]
  | h+1, ws => by
    rw [wings,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · intro m
      rcases m with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;>
        rw [List.length_cons,(wings_mem h u).1 hu]
    · intro l
      cases ws with
      | nil => simp at l
      | cons w ws =>
        have := (wings_mem h ws).2 (by simpa using l)
        cases w
        · exact .inl ⟨ws,this,rfl⟩
        · exact .inr ⟨ws,this,rfl⟩

theorem append_nodup {α : Type} {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (no : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  exact List.pairwise_append.2 ⟨ha,hb,fun x hx y hy e => no x hx (e ▸ hy)⟩

theorem wings_nodup : ∀ h, (wings h).Nodup
  | 0 => by simp [wings]
  | h+1 => by
    refine append_nodup
      (Dial.map_nodup (wings_nodup h) fun _ _ _ _ e => (List.cons.inj e).2)
      (Dial.map_nodup (wings_nodup h) fun _ _ _ _ e => (List.cons.inj e).2) ?_
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.1 hx
    obtain ⟨v,_,e⟩ := List.mem_map.1 hy
    have := (List.cons.inj e).1
    cases this

namespace Dial
variable {D : Dial}

/-- The bay opposite to `v` in the mirror. -/
def image (D : Dial) (v : Fin D.n) : Fin D.n := D.site (-v.val)

theorem image_site (x : Int) : D.image (D.site x) = D.site (-x) := by
  rw [image,site_eq]
  have h : D.site (D.site x).val = D.site x := site_val _
  have h := Int.dvd_neg.2 (site_eq.1 h)
  have e : -((D.site x).val : Int) - -x = -((D.site x).val - x) := by omega
  rwa [e]

theorem image_image (v : Fin D.n) : D.image (D.image v) = v := by
  obtain ⟨x,rfl⟩ := site_cases v
  rw [image_site,image_site,Int.neg_neg]

theorem image_home : D.image D.home = D.home := by
  rw [home,image_site]; rfl

theorem image_under (w w' : Wing) (e : D.reach w' = -D.reach w) (v : Fin D.n) :
    D.under w' (D.image v) = D.image (D.under w v) := by
  obtain ⟨x,rfl⟩ := site_cases v
  rw [image_site,under,under,site_add,site_add,image_site,e]
  congr 1; omega

theorem tidy_mirror {h : Nat} (R : List Act) : ∀ {p : Fin D.n} {L : Fin D.n → Nat},
    D.Tidy h p L R → D.Tidy h (D.image p) (fun v => L (D.image v)) (R.map mirror) := by
  induction R with
  | nil => intro p L t v; exact t _
  | cons a R ih =>
    intro p L t
    have tips : ∀ w w', D.reach w' = -D.reach w → D.Tidy h p L (.tip w :: R) →
        D.Tidy h (D.image p) (fun v => L (D.image v)) (.tip w' :: R.map mirror) := by
      intro w w' e t
      have t2 := ih t.2
      have : (fun v => if D.image v = p then L (D.image v) + 1 else L (D.image v)) =
          fun v => if v = D.image p then L (D.image v) + 1 else L (D.image v) := by
        funext v
        have : D.image v = p ↔ v = D.image p :=
          ⟨fun h => by rw [← h,image_image],fun h => by rw [h,image_image]⟩
        simp only [this]
      rw [this] at t2
      refine ⟨?_,t2⟩
      dsimp only
      rw [image_image,image_under w w' e,image_image]
      exact t.1
    cases a with
    | cw =>
      have t2 := ih (p := D.site (p.val - 1)) t
      have e : D.image (D.site (p.val - 1)) = D.site ((D.image p).val + 1) := by
        rw [image_site,image,site_add]; congr 1; omega
      rw [e] at t2
      exact t2
    | ccw =>
      have t2 := ih (p := D.site (p.val + 1)) t
      have e : D.image (D.site (p.val + 1)) = D.site ((D.image p).val - 1) := by
        rw [image_site,image,Int.sub_eq_add_neg,site_add]; congr 1; omega
      rw [e] at t2
      exact t2
    | tip w =>
      cases w with
      | L => exact tips .L .R (by simp [reach]) t
      | R => exact tips .R .L (by simp [reach]) t

theorem tidy_mirror_home {h : Nat} {R : List Act} (t : D.Tidy h D.home (D.blank h) R) :
    D.Tidy h D.home (D.blank h) (R.map mirror) := by
  have := tidy_mirror R t
  rw [image_home] at this
  have e : (fun v => D.blank h (D.image v)) = D.blank h := by
    funext v
    have : D.image v = D.home ↔ v = D.home :=
      ⟨fun h => by rw [← image_image v,h,image_home],fun h => by rw [h,image_home]⟩
    simp only [blank,this]
  rwa [e] at this

theorem endAim_ccw (s : List Act) (no : ∀ a ∈ s, a ≠ .cw) : ∀ x : Int,
    D.endAim (D.site x) s = D.site (x - clickCount s) := by
  induction s with
  | nil => intro x; exact congrArg D.site (by simp [clickCount])
  | cons a s ih =>
    intro x
    have ih := ih fun a h => no a (by simp [h])
    rw [clickCount_cons]
    cases a with
    | cw => exact absurd rfl (no .cw (by simp))
    | ccw =>
      show D.endAim (D.site ((D.site x).val - 1)) s = _
      rw [Int.sub_eq_add_neg,site_add,ih]; congr 1; simp [isTip]; omega
    | tip w => exact ih x

theorem endAim_cw (s : List Act) (no : ∀ a ∈ s, a ≠ .ccw) : ∀ x : Int,
    D.endAim (D.site x) s = D.site (x + clickCount s) := by
  induction s with
  | nil => intro x; exact congrArg D.site (by simp [clickCount])
  | cons a s ih =>
    intro x
    have ih := ih fun a h => no a (by simp [h])
    rw [clickCount_cons]
    cases a with
    | ccw => exact absurd rfl (no .ccw (by simp))
    | cw =>
      show D.endAim (D.site ((D.site x).val + 1)) s = _
      rw [site_add,ih]; congr 1; simp [isTip]; omega
    | tip w => exact ih x

theorem mirror_cw (ws : List Wing) : ∀ a ∈ (D.whole ws).map mirror, a ≠ .ccw := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
  have := whole_ccw ws b hb
  cases b with
  | cw => exact absurd rfl this
  | ccw => simp [mirror]
  | tip w => cases w <;> simp [mirror]

/-- Turning anticlockwise, the program starts at bay `-d*d`. -/
theorem starts_ccw (x : Int) : D.site (x - (D.d*(D.n-D.d) : Nat)) = D.home ↔
    D.site x = D.site (-(D.d*D.d : Nat)) := by
  have e : ((D.d*(D.n-D.d) : Nat) : Int) = D.n*D.d - (D.d*D.d : Nat) := by
    have := D.room
    rw [Nat.mul_sub_left_distrib,Int.ofNat_sub (Nat.mul_le_mul_left _ (by omega)),Int.ofNat_mul,
      Int.mul_comm]
  rw [home,site_eq,site_eq,e]
  constructor <;> intro ⟨k,hk⟩
  · exact ⟨k+D.d,by rw [Int.mul_add]; omega⟩
  · exact ⟨k-D.d,by rw [Int.mul_sub]; omega⟩

/-- Turning clockwise, the program starts at bay `d*d`. -/
theorem starts_cw (x : Int) : D.site (x + (D.d*(D.n-D.d) : Nat)) = D.home ↔
    D.site x = D.site (D.d*D.d : Nat) := by
  have e : ((D.d*(D.n-D.d) : Nat) : Int) = D.n*D.d - (D.d*D.d : Nat) := by
    have := D.room
    rw [Nat.mul_sub_left_distrib,Int.ofNat_sub (Nat.mul_le_mul_left _ (by omega)),Int.ofNat_mul,
      Int.mul_comm]
  rw [home,site_eq,site_eq,e]
  constructor <;> intro ⟨k,hk⟩
  · exact ⟨k-D.d,by rw [Int.mul_sub]; omega⟩
  · exact ⟨k+D.d,by rw [Int.mul_add]; omega⟩

/-- The shortest programs that turn the key anticlockwise, each with its starting bay. -/
def leftTurning (D : Dial) (k : Nat) : List (Fin D.n × List Act) :=
  (wings (k+1)).map fun ws => (D.site (-(D.d*D.d : Nat)),D.whole ws)

/-- Their mirror images, which turn the key clockwise. -/
def rightTurning (D : Dial) (k : Nat) : List (Fin D.n × List Act) :=
  (wings (k+1)).map fun ws => (D.site (D.d*D.d : Nat),(D.whole ws).map mirror)

/-- All shortest programs for up to `k` missed tips. -/
def programs (D : Dial) (k : Nat) : List (Fin D.n × List Act) := D.leftTurning k ++ D.rightTurning k

theorem programs_iff (co : Nat.gcd D.n D.d = 1) {k : Nat} {p : Fin D.n} {s : List Act} :
    (p,s) ∈ D.programs k ↔
      D.Reliable k p s ∧ clickCount s = D.d*(D.n-D.d) ∧ tipCount s = (k+1)*(D.n-1) := by
  have room := D.room
  have pos := D.pos
  rw [programs,List.mem_append,leftTurning,rightTurning,List.mem_map,List.mem_map]
  constructor
  · intro m
    rcases m with ⟨ws,hw,e⟩ | ⟨ws,hw,e⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have len := (wings_mem _ _).1 hw
      have a := (whole_counts co ws).1
      have r := (reliable_tidy (k := k)).2
        ⟨(endAim_ccw (D := D) _ (whole_ccw ws) _).trans (by rw [a]; exact (starts_ccw _).2 rfl),
          whole_tidy co len⟩
      exact ⟨r.1,a,r.2⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have len := (wings_mem _ _).1 hw
      have a := (whole_counts co ws).1
      have c := mirror_counts (D.whole ws)
      have r := (reliable_tidy (k := k)).2
        ⟨(endAim_cw (D := D) _ (mirror_cw ws) _).trans (by
            rw [c.1,a]; exact (starts_cw _).2 rfl),
          by rw [← List.map_reverse]; exact tidy_mirror_home (whole_tidy co len)⟩
      exact ⟨r.1,c.1.trans a,r.2⟩
  · intro ⟨r,c,t⟩
    have ⟨e,ti⟩ := reliable_tidy.1 ⟨r,t⟩
    have cr : clickCount s.reverse = D.paid D.n := by
      rw [paid_all co,← c]
      unfold clickCount; simp [List.countP_eq_length_filter,List.filter_reverse]
    cases hR : s.reverse with
    | nil =>
      rw [hR] at cr
      have : 0 < D.paid D.n := by
        rw [paid_all co]; exact Nat.mul_pos pos (by omega)
      rw [← cr] at this; simp [clickCount] at this
    | cons a R =>
      rw [hR] at ti cr
      have find : ∀ {R}, D.Tidy (k+1) D.home (D.blank (k+1)) (.ccw :: R) →
          clickCount (.ccw :: R) = D.paid D.n →
          ∃ ws ∈ wings (k+1), (.ccw :: R).reverse = D.whole ws := by
        intro R t c
        obtain ⟨ws,len,e⟩ := whole_only co (Nat.succ_pos k) t c
        exact ⟨ws,(wings_mem _ _).2 len,by rw [e,List.reverse_reverse]⟩
      have hs : s = (a :: R).reverse := by rw [← hR,List.reverse_reverse]
      obtain ⟨x,rfl⟩ := site_cases p
      cases a with
      | ccw =>
        obtain ⟨ws,hw,e1⟩ := find ti cr
        rw [← hs] at e1
        left
        refine ⟨ws,hw,?_⟩
        rw [e1] at e c ⊢
        rw [endAim_ccw _ (whole_ccw ws),c] at e
        rw [(starts_ccw x).1 e]
      | cw =>
        have ti := tidy_mirror_home ti
        have cr := (mirror_counts (Act.cw :: R)).1.trans cr
        obtain ⟨ws,hw,e1⟩ := find ti cr
        have e1 : s.map mirror = D.whole ws := by
          rw [← e1,hs,List.map_reverse]; rfl
        have e1 : s = (D.whole ws).map mirror := by rw [← e1,mirror_mirror]
        right
        refine ⟨ws,hw,?_⟩
        rw [e1] at e c ⊢
        rw [endAim_cw _ (mirror_cw ws),c] at e
        rw [(starts_cw x).1 e]
      | tip w =>
        have := ti.1
        unfold blank at this
        rw [if_pos rfl] at this
        split at this <;> omega

theorem whole_inj {ws vs : List Wing} (len : ws.length = vs.length) (e : D.whole ws = D.whole vs) :
    ws = vs := by
  have := (List.append_inj e (by simpa using len)).1
  have g := congrArg (List.map fun a => match a with | Act.tip w => w | _ => Wing.L) this
  rw [List.map_map,List.map_map] at g
  have i : ∀ l : List Wing, l.map ((fun a => match a with | Act.tip w => w | _ => Wing.L) ∘ Act.tip) = l := by
    intro l; induction l with
    | nil => rfl
    | cons w l ih => rw [List.map_cons,ih]; rfl
  rwa [i,i] at g

theorem clicks_zero {s : List Act} (a : ∀ x ∈ s, x ≠ .cw) (b : ∀ x ∈ s, x ≠ .ccw) :
    clickCount s = 0 := by
  rw [clickCount,List.countP_eq_zero]
  intro x hx
  cases x with
  | cw => exact absurd rfl (a _ hx)
  | ccw => exact absurd rfl (b _ hx)
  | tip w => simp [isTip]

theorem programs_nodup (co : Nat.gcd D.n D.d = 1) (k : Nat) : (D.programs k).Nodup := by
  refine append_nodup ?_ ?_ ?_
  · refine map_nodup (wings_nodup _) fun a ha b hb e => ?_
    exact whole_inj (((wings_mem _ _).1 ha).trans ((wings_mem _ _).1 hb).symm) (Prod.mk.inj e).2
  · refine map_nodup (wings_nodup _) fun a ha b hb e => ?_
    have := congrArg (List.map mirror) (Prod.mk.inj e).2
    rw [mirror_mirror,mirror_mirror] at this
    exact whole_inj (((wings_mem _ _).1 ha).trans ((wings_mem _ _).1 hb).symm) this
  · intro x hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.1 hx
    obtain ⟨b,_,e⟩ := List.mem_map.1 hy
    have e := (Prod.mk.inj e).2
    have z := clicks_zero (whole_ccw a) (by rw [← e]; exact mirror_cw b)
    rw [(whole_counts co a).1] at z
    have := Nat.mul_pos D.pos (show 0 < D.n - D.d by have := D.room; omega)
    omega

/-- **The shortest programs.** On a coprime ring there are exactly `2^(k+2)` shortest programs that
win in spite of up to `k` missed tips. -/
theorem hand_switch (co : Nat.gcd D.n D.d = 1) (k : Nat) :
    (D.programs k).Nodup ∧ (D.programs k).length = 2^(k+2) ∧
      ∀ p s, (p,s) ∈ D.programs k ↔
        D.Reliable k p s ∧ ∀ p' s', D.Reliable k p' s' → s.length ≤ s'.length := by
  refine ⟨programs_nodup co k,?_,fun p s => ?_⟩
  · rw [programs,List.length_append,leftTurning,rightTurning,List.length_map,List.length_map,
      wings_length,Nat.pow_succ 2 (k+1)]; omega
  · rw [programs_iff co]
    constructor
    · intro ⟨r,c,t⟩
      refine ⟨r,fun p' s' r' => ?_⟩
      have ⟨a,b⟩ := least_cost co r'
      rw [← clicks_tips s,← clicks_tips s']; omega
    · intro ⟨r,m⟩
      have ⟨a,b⟩ := least_cost co r
      have ex : (D.site (-(D.d*D.d : Nat)),D.whole (List.replicate (k+1) .L)) ∈ D.programs k :=
        List.mem_append.2 (.inl (List.mem_map.2 ⟨_,(wings_mem _ _).2 (by simp),rfl⟩))
      have ⟨r1,c1,t1⟩ := (programs_iff co).1 ex
      have := m _ _ r1
      rw [← clicks_tips s,← clicks_tips (D.whole _)] at this
      exact ⟨r,by omega,by omega⟩

/-- **The price.** A shortest program has `d(n-d)` clicks and `(k+1)(n-1)` tips, all clicks go the
same way, and half of the programs turn clockwise. -/
theorem hand_switch_price (co : Nat.gcd D.n D.d = 1) (k : Nat) :
    (∀ q ∈ D.programs k, clickCount q.2 = D.d*(D.n-D.d) ∧ tipCount q.2 = (k+1)*(D.n-1)) ∧
      (D.leftTurning k).length = 2^(k+1) ∧ (∀ q ∈ D.leftTurning k, ∀ a ∈ q.2, a ≠ .cw) ∧
      (D.rightTurning k).length = 2^(k+1) ∧ (∀ q ∈ D.rightTurning k, ∀ a ∈ q.2, a ≠ .ccw) := by
  refine ⟨fun q h => ((programs_iff (p := q.1) (s := q.2) co).1 h).2,?_,?_,?_,?_⟩
  · rw [leftTurning,List.length_map,wings_length]
  · intro q h
    obtain ⟨ws,_,rfl⟩ := List.mem_map.1 h
    exact whole_ccw ws
  · rw [rightTurning,List.length_map,wings_length]
  · intro q h
    obtain ⟨ws,_,rfl⟩ := List.mem_map.1 h
    exact mirror_cw ws

/-- **When it can be done.** A winning program exists exactly when `n` and `d` have no common
divisor. -/
theorem solvable_iff (k : Nat) : (∃ p s, D.Reliable k p s) ↔ Nat.gcd D.n D.d = 1 := by
  constructor
  · intro ⟨p,s,r⟩
    have ⟨_,S⟩ := reliable_iff.1 r
    have S := S _ (List.Sublist.refl _) (by omega)
    rw [gathered_iff (trail_no s p)] at S
    have keep : ∀ (s : List Act) (p v : Fin D.n), ((Nat.gcd D.n D.d : Nat) : Int) ∣
        (follow (D.trail p s) v).val - v.val := by
      intro s
      induction s with
      | nil => intro p v; exact ⟨0,by simp [trail,follow]⟩
      | cons a s ih =>
        intro p v
        cases a with
        | cw => exact ih _ v
        | ccw => exact ih _ v
        | tip w =>
          rw [trail,follow]
          dsimp only
          split
          · next e =>
            subst e
            have a := ih v (D.under w v)
            have b : ((Nat.gcd D.n D.d : Nat) : Int) ∣ (D.under w v).val - v.val := by
              have n1 : ((Nat.gcd D.n D.d : Nat) : Int) ∣ D.n :=
                Int.ofNat_dvd.2 (Nat.gcd_dvd_left _ _)
              have d1 : ((Nat.gcd D.n D.d : Nat) : Int) ∣ D.reach w := by
                cases w with
                | L => exact Int.dvd_neg.2 (Int.ofNat_dvd.2 (Nat.gcd_dvd_right _ _))
                | R => exact Int.ofNat_dvd.2 (Nat.gcd_dvd_right _ _)
              have h : D.site (D.under w v).val = D.site (v.val + D.reach w) := site_val _
              have h := Int.dvd_add (Int.dvd_trans n1 (site_eq.1 h)) d1
              have e : ((D.under w v).val : Int) - (v.val + D.reach w) + D.reach w =
                (D.under w v).val - v.val := by omega
              rwa [e] at h
            have := Int.dvd_add a b
            have e : ((follow (D.trail v s) (D.under w v)).val : Int) - (D.under w v).val +
              ((D.under w v).val - v.val) = (follow (D.trail v s) (D.under w v)).val - v.val := by
              omega
            rwa [e] at this
          · exact ih p v
    have one : (D.site 1).val = 1 := site_small (D := D) (i := 1) (by
      have := D.room; have := D.pos; omega)
    have zero : D.home.val = 0 := site_small (D := D) (i := 0) D.npos
    have := keep s p (D.site 1)
    rw [S,one,zero] at this
    have := Int.dvd_neg.2 this
    have : Nat.gcd D.n D.d ∣ 1 := Int.ofNat_dvd.1 (by simpa using this)
    exact Nat.dvd_one.1 this
  · intro co
    have ex : (D.site (-(D.d*D.d : Nat)),D.whole (List.replicate (k+1) .L)) ∈ D.programs k :=
      List.mem_append.2 (.inl (List.mem_map.2 ⟨_,(wings_mem _ _).2 (by simp),rfl⟩))
    exact ⟨_,_,((programs_iff co).1 ex).1⟩

end Dial

namespace Dial
variable {D : Dial}

/-! ## A ratchet and a single wing -/

/-- A program that clicks only clockwise and tips only with wing `w`. -/
def OneWay (w : Wing) (s : List Act) : Prop := ∀ a ∈ s, a = .cw ∨ a = .tip w

/-- The clicks between two bays when only wing `w` is there: `d` for the clockwise wing and
`n-d` for the other. -/
def stride (D : Dial) : Wing → Nat
  | .L => D.n - D.d
  | .R => D.d

/-- The `m` bays still to be emptied, one after the other. -/
def loop (D : Dial) (w : Wing) (h : Nat) : Nat → List Act
  | 0 => []
  | m+1 => List.replicate h (.tip w) ++ (List.replicate (D.stride w) .cw ++ D.loop w h m)

/-- The only bay that can join the row by wing `w`. -/
def nextBay (D : Dial) (lo : Int) (m : Nat) : Wing → Int
  | .L => lo + m*D.d
  | .R => lo - D.d

/-- The new lower end of the row when bay `x` has joined. -/
def newLow (D : Dial) (x : Int) (m : Nat) : Wing → Int
  | .L => x - m*D.d
  | .R => x

theorem stride_pos (w : Wing) : 0 < D.stride w ∧ D.stride w < D.n := by
  have := D.room; have := D.pos
  cases w <;> simp only [stride] <;> omega

theorem row_join {w : Wing} {lo x : Int} {m : Nat} (h : D.site x = D.site (D.nextBay lo m w))
    (v : Fin D.n) : D.Row (D.newLow x m w) (m+1) v ↔ v = D.site x ∨ D.Row lo m v := by
  cases w with
  | L => exact row_high h rfl v
  | R => exact row_low h v

theorem next_out (co : Nat.gcd D.n D.d = 1) {w : Wing} {lo : Int} {m : Nat} (lt : m < D.n) :
    ¬ D.Row lo m (D.site (D.nextBay lo m w)) := by
  cases w with
  | L => exact row_new co lt
  | R => exact row_new_low co lt

theorem next_in {w : Wing} {lo x : Int} {m : Nat} (pos : 0 < m)
    (h : D.site x = D.site (D.nextBay lo m w)) : D.Row lo m (D.under w (D.site x)) := by
  cases w with
  | L => exact near_high pos h
  | R => exact near_low pos h

theorem next_only {w : Wing} {lo x : Int} {m : Nat} (out : ¬ D.Row lo m (D.site x))
    (near : D.Row lo m (D.under w (D.site x))) : D.site x = D.site (D.nextBay lo m w) := by
  rcases edge out near with ⟨rfl,e⟩ | ⟨rfl,e⟩ <;> exact e

/-- The clockwise clicks back from `x` to the next bay. -/
def down (D : Dial) (x lo : Int) (m : Nat) (w : Wing) : Int := (x - D.nextBay lo m w) % D.n

theorem down_eq {x lo r : Int} {m : Nat} {w : Wing} (h : (D.n : Int) ∣ x - r - D.nextBay lo m w)
    (a : 0 ≤ r) (b : r < D.n) : D.down x lo m w = r := by
  obtain ⟨k,h⟩ := h
  have : x - D.nextBay lo m w = r + D.n*k := by omega
  rw [down,this,Int.add_mul_emod_self_left,Int.emod_eq_of_lt a b]

theorem down_split (x lo : Int) (m : Nat) (w : Wing) : ∃ k r : Int,
    x - D.nextBay lo m w = D.n*k + r ∧ 0 ≤ r ∧ r < D.n ∧ D.down x lo m w = r := by
  obtain ⟨k,r,e,a,b⟩ := D.split_n (x - D.nextBay lo m w)
  exact ⟨k,r,e,a,b,down_eq ⟨k,by omega⟩ a b⟩

theorem down_step (x lo : Int) (m : Nat) (w : Wing) :
    D.down x lo m w ≤ D.down (x + -1) lo m w + 1 := by
  obtain ⟨k,r,e,a,b,d⟩ := down_split (D := D) x lo m w
  have := Int.emod_nonneg (x + -1 - D.nextBay lo m w) (b := D.n) (by have := D.npos; omega)
  rw [d]
  by_cases z : r = 0
  · unfold down; omega
  · rw [down_eq (r := r-1) ⟨k,by omega⟩ (by omega) (by omega)]; omega

/-- When a bay has just joined, the next one is a full stride away. -/
theorem down_join {w : Wing} {x : Int} {m : Nat} :
    D.down x (D.newLow x m w) (m+1) w = D.stride w := by
  have ⟨a,b⟩ := stride_pos (D := D) w
  refine down_eq ?_ (by omega) (by omega)
  cases w with
  | L =>
    refine ⟨-1,?_⟩
    have := D.room
    simp only [nextBay,newLow,stride]
    rw [Int.ofNat_succ,Int.add_mul]; omega
  | R => exact ⟨0,by simp only [nextBay,newLow,stride]; omega⟩

/-- The clicks still to come for a ratchet and one wing. -/
theorem price_one (co : Nat.gcd D.n D.d = 1) (w : Wing) : ∀ (R : List Act) (x : Int)
    (G : Fin D.n → Prop) (lo : Int) (m : Nat), OneWay w R → m < D.n →
      (∀ v, G v → D.Row lo m v) → D.Grown (D.site x) G R →
      (((D.n-m-1)*D.stride w : Nat) : Int) + D.down x lo m w ≤ clickCount R
  | [], _, _, _, _, _, lt, sub, g => absurd (sub _ (g _)) (row_new co lt)
  | .cw :: R, x, G, lo, m, one, lt, sub, g => by
    have g : D.Grown (D.site ((D.site x).val - 1)) G R := g
    rw [Int.sub_eq_add_neg,site_add] at g
    have := price_one co w R _ G lo m (fun a h => one a (by simp [h])) lt sub g
    have s := down_step (D := D) x lo m w
    rw [clickCount_cons]; simp only [isTip]; simp; omega
  | .ccw :: R, _, _, _, _, one, _, _, _ => by
    rcases one .ccw (by simp) with h | h <;> cases h
  | .tip v :: R, x, G, lo, m, one, lt, sub, g => by
    have g : D.Grown (D.site x) _ R := g
    have hv : v = w := by
      rcases one (.tip v) (by simp) with h | h
      · cases h
      · cases h; rfl
    subst hv
    have one : OneWay v R := fun a h => one a (by simp [h])
    rw [clickCount_cons]
    simp only [isTip,if_true,Nat.add_zero]
    by_cases new : ¬ D.Row lo m (D.site x) ∧ D.Row lo m (D.under v (D.site x))
    · have e := next_only new.1 new.2
      have z : D.down x lo m v = 0 := by
        refine down_eq ?_ (by omega) (by have := D.npos; omega)
        have := site_eq.1 e
        rwa [show x - 0 - D.nextBay lo m v = x - D.nextBay lo m v by omega]
      rw [z]
      by_cases full : m+1 = D.n
      · rw [show D.n-m-1 = 0 by omega]; omega
      · have := price_one co v R x _ (D.newLow x m v) (m+1) one (by omega) (by
          intro u hu
          rw [row_join e]
          rcases hu with h | h
          · exact .inr (sub u h)
          · exact .inl h.1) g
        rw [down_join] at this
        have q : (D.n-m-1)*D.stride v = (D.n-(m+1)-1)*D.stride v + D.stride v := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
    · refine price_one co v R x _ lo m one lt (fun u hu => ?_) g
      rcases hu with h | ⟨rfl,h⟩
      · exact sub u h
      · apply Classical.byContradiction
        intro out
        exact new ⟨out,sub _ h⟩

theorem tidy_cw {h : Nat} {x : Int} {L : Fin D.n → Nat} {R : List Act} (t : Nat) :
    D.Tidy h (D.site x) L (List.replicate t .cw ++ R) ↔ D.Tidy h (D.site (x-t)) L R := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have : D.Tidy h (D.site x) L (List.replicate (t+1) .cw ++ R) ↔
        D.Tidy h (D.site ((D.site x).val - 1)) L (List.replicate t .cw ++ R) := Iff.rfl
    rw [this,Int.sub_eq_add_neg,site_add,ih,show x + -1 - (t : Int) = x - (t+1 : Nat) by omega]

theorem clickCount_cw (t : Nat) : clickCount (List.replicate t .cw) = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ,clickCount_cons,ih]; rfl

theorem oneWay_append {w : Wing} {a b : List Act} (h : OneWay w (a ++ b)) : OneWay w b :=
  fun x hx => h x (List.mem_append.2 (.inr hx))

/-- At the lowest price a ratcheted key with one wing has no choice at all. -/
theorem stage_one (co : Nat.gcd D.n D.d = 1) {w : Wing} {h m : Nat} {lo x : Int}
    {L : Fin D.n → Nat} {R : List Act} (hpos : 0 < h) (lt : m < D.n)
    (one : OneWay w R) (s : D.down x lo m w = D.stride w)
    (f : D.Full h L lo m) (t : D.Tidy h (D.site x) L R)
    (c : clickCount R = (D.n-m)*D.stride w) :
    ∃ (R' : List Act) (y : Int), D.site y = D.site (D.nextBay lo m w) ∧
      R = List.replicate (D.stride w) .cw ++ (List.replicate h (.tip w) ++ R') ∧ OneWay w R' ∧
      D.Tidy h (D.site y) (fun v => if v = D.site y then h else L v) R' ∧
      clickCount R' = (D.n-(m+1))*D.stride w := by
  have q : (D.n-m)*D.stride w = (D.n-m-1)*D.stride w + D.stride w := by
    rw [← Nat.succ_mul]; congr 1; omega
  obtain ⟨z,r,e,_,b,d⟩ := down_split (D := D) x lo m w
  rw [d] at s
  have clicks : ∀ i, i ≤ D.stride w → ∃ R', R = List.replicate i .cw ++ R' ∧ OneWay w R' ∧
      D.Tidy h (D.site (x-i)) L R' ∧ clickCount R' + i = (D.n-m)*D.stride w := by
    intro i
    induction i with
    | zero => intro _; exact ⟨R,by simp,one,by simpa using t,by simpa using c⟩
    | succ i ih =>
      intro hi
      obtain ⟨R1,e1,o1,t1,c1⟩ := ih (by omega)
      have g : D.down (x-i) lo m w = D.stride w - i :=
        down_eq ⟨z,by omega⟩ (by omega) (by omega)
      cases R1 with
      | nil =>
        have a := t1 (D.site (lo + m*D.d))
        have := (f _).2 (row_new co lt)
        omega
      | cons u R1 =>
        rcases o1 u (by simp) with rfl | rfl
        · refine ⟨R1,by rw [e1,replicate_step],fun a h => o1 a (by simp [h]),?_,?_⟩
          · have t1 : D.Tidy h (D.site ((D.site (x-i)).val - 1)) L R1 := t1
            rw [Int.sub_eq_add_neg,site_add] at t1
            rwa [show x - ((i+1 : Nat) : Int) = x - i + -1 by omega]
          · rw [clickCount_cons] at c1
            simp only [isTip] at c1; simp at c1; omega
        · exfalso
          have l := t1.1
          have near : D.Row lo m (D.under w (D.site (x-i))) := by
            apply Classical.byContradiction
            intro o
            have := (f _).2 o; omega
          have out : ¬ D.Row lo m (D.site (x-i)) := by
            intro r
            have := (f _).1 r
            have := (f _).1 near
            omega
          have e := site_eq.1 (next_only out near)
          have : D.down (x-i) lo m w = 0 := by
            refine down_eq ?_ (by omega) (by have := D.npos; omega)
            rwa [show x - (i:Int) - 0 - D.nextBay lo m w = x - i - D.nextBay lo m w by omega]
          omega
  obtain ⟨R1,e1,o1,t1,c1⟩ := clicks _ (Nat.le_refl _)
  have land : D.site (x - D.stride w) = D.site (D.nextBay lo m w) :=
    site_eq.2 ⟨z,by omega⟩
  generalize x - (D.stride w : Int) = y at t1 land
  have out : ¬ D.Row lo m (D.site y) := by rw [land]; exact next_out co lt
  have tips : ∀ i, i ≤ h → ∃ R', R1 = List.replicate i (.tip w) ++ R' ∧ OneWay w R' ∧
      D.Tidy h (D.site y) (fun v => if v = D.site y then i else L v) R' ∧
      clickCount R' = clickCount R1 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨R1,rfl,o1,?_,rfl⟩
      have : (fun v => if v = D.site y then 0 else L v) = L := by
        funext v; split
        · next e => rw [e,(f _).2 out]
        · rfl
      rwa [this]
    | succ i ih =>
      intro hi
      obtain ⟨R2,e2,o2,t2,c2⟩ := ih (by omega)
      have sub : ∀ v, h ≤ (if v = D.site y then i else L v) → D.Row lo m v := by
        intro v hv
        apply Classical.byContradiction
        intro o
        split at hv
        · omega
        · have := (f v).2 o; omega
      cases R2 with
      | nil =>
        have := t2 (D.site y)
        dsimp only at this
        rw [if_pos rfl] at this; omega
      | cons u R2 =>
        have o3 : OneWay w R2 := fun a h => o2 a (by simp [h])
        rcases o2 u (by simp) with rfl | rfl
        · exfalso
          have t2 : D.Tidy h (D.site ((D.site y).val - 1)) _ R2 := t2
          rw [Int.sub_eq_add_neg,site_add] at t2
          have p := price_one co w R2 _ _ lo m o3 lt sub (t2.grown (Nat.le_refl h))
          have nn : 0 ≤ D.down (y + -1) lo m w :=
            Int.emod_nonneg _ (by have := D.npos; omega)
          rw [clickCount_cons] at c2
          simp only [isTip] at c2; simp at c2
          omega
        · refine ⟨R2,by rw [e2,replicate_step],o3,?_,?_⟩
          · have t3 := t2.2
            have : (fun v => if v = D.site y then (if v = D.site y then i else L v) + 1
                else if v = D.site y then i else L v) = fun v => if v = D.site y then i+1 else L v := by
              funext v; split <;> rfl
            rwa [this] at t3
          · rw [← c2,clickCount_cons]; rfl
  obtain ⟨R2,e2,o2,t2,c2⟩ := tips h (Nat.le_refl _)
  refine ⟨R2,y,land,by rw [e1,e2],o2,t2,?_⟩
  rw [show D.n-(m+1) = D.n-m-1 by omega]
  omega

theorem loop_back (w : Wing) (h m : Nat) : (D.loop w h (m+1)).reverse = (D.loop w h m).reverse ++
    (List.replicate (D.stride w) .cw ++ List.replicate h (.tip w)) := by
  rw [loop,List.reverse_append,List.reverse_append,List.reverse_replicate,List.reverse_replicate,
    List.append_assoc]

theorem blank_down (w : Wing) : D.down 0 0 1 w = D.stride w := by
  have := down_join (D := D) (w := w) (x := 0) (m := 0)
  have e : D.newLow 0 0 w = 0 := by cases w <;> simp [newLow]
  rwa [e] at this

theorem loop_only (co : Nat.gcd D.n D.d = 1) {w : Wing} {h : Nat} {R : List Act} (hpos : 0 < h)
    (one : OneWay w R) (t : D.Tidy h D.home (D.blank h) R)
    (c : clickCount R = (D.n-1)*D.stride w) : R = (D.loop w h (D.n-1)).reverse := by
  have room := D.room
  have go : ∀ m, m+1 ≤ D.n → ∃ R' L lo x, R = (D.loop w h m).reverse ++ R' ∧ OneWay w R' ∧
      D.Full h L lo (m+1) ∧ D.down x lo (m+1) w = D.stride w ∧ D.Tidy h (D.site x) L R' ∧
      clickCount R' = (D.n-(m+1))*D.stride w := by
    intro m
    induction m with
    | zero => intro _; exact ⟨R,_,0,0,rfl,one,blank_full h,blank_down w,t,c⟩
    | succ m ih =>
      intro lt
      obtain ⟨R1,L,lo,x,e,o,f,s,t1,c1⟩ := ih (by omega)
      obtain ⟨R2,y,land,e2,o2,t2,c2⟩ := stage_one co hpos (by omega) o s f t1 c1
      refine ⟨R2,_,D.newLow y (m+1) w,y,?_,o2,full_next f (row_join land),down_join,t2,c2⟩
      rw [e,e2,loop_back]; simp only [List.append_assoc]
  obtain ⟨R1,L,lo,x,e,_,f,_,t1,c1⟩ := go (D.n-1) (by omega)
  rw [show D.n-1+1 = D.n by omega] at f c1
  rw [Nat.sub_self,Nat.zero_mul] at c1
  have all : ∀ v, L v = h := fun v => (f v).1 (row_all co lo v)
  have : R1 = [] := by
    cases R1 with
    | nil => rfl
    | cons a R1 =>
      rw [clickCount_cons] at c1
      cases a with
      | cw => simp [isTip] at c1
      | ccw => simp [isTip] at c1
      | tip v => have := t1.1; rw [all,all] at this; omega
  rw [e,this,List.append_nil]

theorem loop_tidy (co : Nat.gcd D.n D.d = 1) (w : Wing) (h : Nat) :
    D.Tidy h D.home (D.blank h) (D.loop w h (D.n-1)).reverse := by
  have room := D.room
  have go : ∀ m, m+1 ≤ D.n → ∀ R, (∀ L lo x, D.Full h L lo (m+1) →
      D.down x lo (m+1) w = D.stride w → D.Tidy h (D.site x) L R) →
      D.Tidy h D.home (D.blank h) ((D.loop w h m).reverse ++ R) := by
    intro m
    induction m with
    | zero => intro _ R r; exact r _ 0 0 (blank_full h) (blank_down w)
    | succ m ih =>
      intro lt R r
      rw [loop_back,List.append_assoc,List.append_assoc]
      refine ih (by omega) _ fun L lo x f s => ?_
      rw [tidy_cw]
      obtain ⟨z,r1,e,_,_,d⟩ := down_split (D := D) x lo (m+1) w
      have land : D.site (x - D.stride w) = D.site (D.nextBay lo (m+1) w) :=
        site_eq.2 ⟨z,by have := d.symm.trans s; omega⟩
      have out := next_out co (D := D) (w := w) (lo := lo) (m := m+1) (by omega)
      rw [← land] at out
      have t := tips_allowed (D := D) (h := h) (y := x - D.stride w) (L := L) (R := R)
        (List.replicate h w) (by
          intro v hv
          rw [List.eq_of_mem_replicate hv]
          exact (f _).1 (next_in (by omega) land)) 0 (by simp)
        (r _ _ _ (full_next f (row_join land)) down_join)
      have : (fun v => if v = D.site (x - D.stride w) then 0 else L v) = L := by
        funext v; split
        · next e => rw [e,(f _).2 out]
        · rfl
      rwa [this,List.map_replicate] at t
  have := go (D.n-1) (by omega) [] (by
    intro L lo x f _ v
    rw [show D.n-1+1 = D.n by omega] at f
    exact (f v).1 (row_all co lo v))
  rwa [List.append_nil] at this

theorem loop_counts (w : Wing) (h m : Nat) : clickCount (D.loop w h m) = m*D.stride w ∧
    tipCount (D.loop w h m) = h*m ∧ OneWay w (D.loop w h m) := by
  induction m with
  | zero => exact ⟨by simp [loop,clickCount],rfl,fun a h => by simp [loop] at h⟩
  | succ m ih =>
    have a : clickCount (List.replicate h (.tip w)) = 0 := by
      have := clickCount_tips (List.replicate h w)
      rwa [List.map_replicate] at this
    have b := clicks_tips (List.replicate h (.tip w))
    have c := clicks_tips (List.replicate (D.stride w) .cw)
    rw [List.length_replicate] at b c
    rw [clickCount_cw] at c
    refine ⟨?_,?_,fun x hx => ?_⟩
    · rw [loop,clickCount_append,clickCount_append,ih.1,a,clickCount_cw,Nat.succ_mul]; omega
    · rw [loop,tipCount_append,tipCount_append,ih.2.1,Nat.mul_succ]; omega
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inr (List.eq_of_mem_replicate hx)
      · rcases List.mem_append.1 hx with hx | hx
        · exact .inl (List.eq_of_mem_replicate hx)
        · exact ih.2.2 x hx

/-- **A ratchet and one wing.** If the key turns only clockwise and has only the clockwise wing, a
reliable program needs `d(n-1)` clicks. With only the other wing it needs `(n-d)(n-1)`. The fewest
tips stay `(k+1)(n-1)`, and in both cases there is exactly one shortest program. -/
theorem one_wing (co : Nat.gcd D.n D.d = 1) (k : Nat) (w : Wing) :
    clickCount (D.loop w (k+1) (D.n-1)) = D.stride w*(D.n-1) ∧
    tipCount (D.loop w (k+1) (D.n-1)) = (k+1)*(D.n-1) ∧
    ∀ p s, OneWay w s → D.Reliable k p s →
      D.stride w*(D.n-1) ≤ clickCount s ∧ (k+1)*(D.n-1) ≤ tipCount s := by
  have room := D.room
  have pos := D.pos
  refine ⟨by rw [(loop_counts w _ _).1,Nat.mul_comm],(loop_counts w _ _).2.1,fun p s one r => ?_⟩
  refine ⟨?_,(least_cost co r).2⟩
  have ⟨e,S⟩ := reliable_iff.1 r
  have S0 := S _ (List.Sublist.refl _) (by omega)
  rw [gathered_iff (trail_no s p)] at S0
  have g := grown_of_follow (D := D) s.reverse p (· = D.home) (by
    rw [List.reverse_reverse]; exact S0)
  rw [List.reverse_reverse,e] at g
  have := price_one co w s.reverse 0 (· = D.home) 0 1 (fun a h => one a (by simpa using h))
    (by omega) (by
      intro v hv
      exact ⟨0,by omega,by rw [hv]; simp [home]⟩) g
  have c : clickCount s.reverse = clickCount s := by
    unfold clickCount; simp [List.countP_eq_length_filter,List.filter_reverse]
  rw [blank_down,c] at this
  have q : (D.n-1)*D.stride w = (D.n-1-1)*D.stride w + D.stride w := by
    rw [← Nat.succ_mul]; congr 1; omega
  rw [Nat.mul_comm]
  omega

theorem one_wing_only (co : Nat.gcd D.n D.d = 1) (k : Nat) (w : Wing) (p : Fin D.n) (s : List Act) :
    (OneWay w s ∧ D.Reliable k p s ∧
      ∀ p' s', OneWay w s' → D.Reliable k p' s' → s.length ≤ s'.length) ↔
      p = D.site (D.stride w) ∧ s = D.loop w (k+1) (D.n-1) := by
  have ⟨a,b,bound⟩ := one_wing co k w
  have cnt := loop_counts (D := D) w (k+1) (D.n-1)
  have no : ∀ a ∈ D.loop w (k+1) (D.n-1), a ≠ .ccw := by
    intro a ha
    rcases cnt.2.2 a ha with h | h <;> rw [h] <;> simp
  have start : ∀ x : Int, D.site (x + (D.stride w*(D.n-1) : Nat)) = D.home ↔
      D.site x = D.site (D.stride w) := by
    intro x
    have e : ((D.stride w*(D.n-1) : Nat) : Int) = D.n*D.stride w - D.stride w := by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one,Int.ofNat_sub (Nat.le_mul_of_pos_right _ D.npos),
        Int.ofNat_mul,Int.mul_comm]
    rw [home,site_eq,site_eq,e]
    constructor <;> intro ⟨k,hk⟩
    · exact ⟨k-D.stride w,by rw [Int.mul_sub]; omega⟩
    · exact ⟨k+D.stride w,by rw [Int.mul_add]; omega⟩
  have good : D.Reliable k (D.site (D.stride w)) (D.loop w (k+1) (D.n-1)) :=
    ((reliable_tidy (k := k)).2 ⟨(endAim_cw (D := D) _ no _).trans (by
      rw [a]; exact (start _).2 rfl),loop_tidy co w (k+1)⟩).1
  constructor
  · intro ⟨one,r,m⟩
    have ⟨c,d⟩ := bound p s one r
    have := m _ _ cnt.2.2 good
    rw [← clicks_tips s,← clicks_tips (D.loop _ _ _),a,b] at this
    have ⟨e,t⟩ := reliable_tidy.1 ⟨r,(by omega : tipCount s = (k+1)*(D.n-1))⟩
    have cr : clickCount s.reverse = (D.n-1)*D.stride w := by
      have : clickCount s.reverse = clickCount s := by
        unfold clickCount; simp [List.countP_eq_length_filter,List.filter_reverse]
      rw [this,Nat.mul_comm]; omega
    have u := loop_only co (Nat.succ_pos k) (fun a h => one a (by simpa using h)) t cr
    have hs : s = D.loop w (k+1) (D.n-1) := by
      rw [← List.reverse_reverse s,u,List.reverse_reverse]
    refine ⟨?_,hs⟩
    obtain ⟨x,rfl⟩ := site_cases p
    rw [hs,endAim_cw _ no,a] at e
    exact (start x).1 e
  · rintro ⟨rfl,rfl⟩
    refine ⟨cnt.2.2,good,fun p' s' o r => ?_⟩
    have ⟨c,d⟩ := bound p' s' o r
    rw [← clicks_tips s',← clicks_tips (D.loop _ _ _)]; omega

/-! ## Crown Key -/

/-- **The fewest actions** of a program that survives `k` missed tips. -/
theorem fewest_actions (co : Nat.gcd D.n D.d = 1) (k : Nat) :
    (∃ p s, D.Reliable k p s ∧ s.length = D.d*(D.n-D.d) + (k+1)*(D.n-1)) ∧
      ∀ p s, D.Reliable k p s → D.d*(D.n-D.d) + (k+1)*(D.n-1) ≤ s.length := by
  constructor
  · have ex : (D.site (-(D.d*D.d : Nat)),D.whole (List.replicate (k+1) .L)) ∈ D.programs k :=
      List.mem_append.2 (.inl (List.mem_map.2 ⟨_,(wings_mem _ _).2 (by simp),rfl⟩))
    have ⟨r,c,t⟩ := (programs_iff co).1 ex
    exact ⟨_,_,r,by rw [← clicks_tips,c,t]⟩
  · intro p s r
    have ⟨a,b⟩ := least_cost co r
    rw [← clicks_tips s]; omega

/-- Eight bays and wings that reach three bays. -/
def crown : Dial := ⟨8,3,by decide,by decide⟩

/-- The puzzle Crown Key takes 22 actions, or 29 if one tip may be missed. There are 4 and 8
shortest programs. -/
theorem crown_key :
    (∃ p s, crown.Reliable 0 p s ∧ s.length = 22) ∧ (∀ p s, crown.Reliable 0 p s → 22 ≤ s.length) ∧
    (∃ p s, crown.Reliable 1 p s ∧ s.length = 29) ∧ (∀ p s, crown.Reliable 1 p s → 29 ≤ s.length) ∧
    (crown.programs 0).length = 4 ∧ (crown.programs 1).length = 8 :=
  have co : Nat.gcd crown.n crown.d = 1 := by decide
  ⟨(fewest_actions co 0).1,(fewest_actions co 0).2,(fewest_actions co 1).1,(fewest_actions co 1).2,
    (hand_switch co 0).2.1,(hand_switch co 1).2.1⟩

end Dial

end HandSwitch
