-- WORK IN PROGRESS: 0 sorry left in this part
-- Open: the claim hand_switch of research/puzzles/hand_switch.md. Complete here: switch_turns (switch_turns, switch_turns_least, least_tips, thick_survives) and switch_undo (Dial.undo_heights, Dial.undo_named).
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
  | cons a s ih => intro t; exact ih _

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

end HandSwitch
