-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

section
variable {n : Nat} {A : Nat → Prop}

/-! ## Uniform poses -/

/-- Bar `j` stands at setting `σ j`, and all bars are in the mode `m`. -/
def uni (σ : Fin n → Nat) (m : Nat) : Fin n → Nat := fun j => place n j.val (σ j) m

def Two (b i s : Nat) : Prop := s = b ∨ s = flip i b

theorem Ok.symm {i j p q : Nat} (h : Ok n A i j p q) : Ok n A j i q p := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem legal_of (hn : 0 < n) {p : Fin n → Nat} (small : ∀ j, p j < size n)
    (ok : ∀ u v, u ≠ v → Ok n A u.val v.val (p u) (p v)) : (bars n A).Legal p where
  low j := by have := small j; simp only [bars]; omega
  fit u v ne := ok u v ne

theorem ok_same {u v s t x y : Nat} (hx : x < len n) (hy : y < len n)
    (h : Same n A s x t y) : Ok n A u v (place n u s x) (place n v t y) := by
  refine Or.inl ?_
  rw [place_lab hx,place_lab hy,place_mode hx,place_mode hy]
  exact h

theorem same_two {b i s t m l : Nat} (hs : Two b i s) (ht : Two b i t) (as : A s) (at' : A t)
    (near : Near m l) (dm : dir n m = i) (dl : dir n l = i) : Same n A s m t l where
  left := as
  right := at'
  near := near
  link := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨dm.trans dl.symm,by rw [dm]⟩
    · exact Or.inr ⟨dm.trans dl.symm,by rw [dm,flip_flip]⟩
    · exact Or.inl rfl

theorem half_iff {j p q : Nat} (hj : j < n) (hp : p < size n) (hq : q < size n)
    (h : (lab n j p).testBit j = (lab n j q).testBit j) : cut n ≤ p ↔ cut n ≤ q := by
  rw [lab_read hj hp,lab_read hj hq] at h
  simpa using h

theorem half_place {j s t x y : Nat} (hj : j < n) (hs : s < 2^n) (ht : t < 2^n)
    (hx : x < len n) (hy : y < len n) (h : s.testBit j = t.testBit j) :
    cut n ≤ place n j s x ↔ cut n ≤ place n j t y :=
  half_iff hj (place_lt hj hs hx) (place_lt hj ht hy) (by rw [place_lab hx,place_lab hy]; exact h)

theorem near_place {j s x y : Nat} (h : Near x y) : Near (place n j s x) (place n j s y) := by
  unfold Near place at *; omega

/-- All bars change the mode together. -/
theorem retune (hn : 0 < n) {σ : Fin n → Nat} (hσ : ∀ j, σ j < 2^n) {m m' : Nat}
    (hm : m < len n) (hm' : m' < len n)
    (ok : ∀ x y, Between m x m' → Between m y m' → Near x y →
      ∀ u v, u ≠ v → Same n A (σ u) x (σ v) y) :
    Drift ((bars n A).play (eyes n)) (uni σ m) (uni σ m') := by
  have one : ∀ a b, Between m a m' → Between m b m' → Near a b →
      Drift ((bars n A).play (eyes n)) (uni σ a) (uni σ b) := by
    intro a b ha hb ab
    have la : a < len n := by unfold Between at ha; omega
    have lb : b < len n := by unfold Between at hb; omega
    apply shift
    · intro j; exact near_place ab
    · intro r hr
      have : ∀ j, ∃ x, Between m x m' ∧ (x = a ∨ x = b) ∧ r j = place n j.val (σ j) x := by
        intro j
        rcases hr j with h | h
        · exact ⟨a,ha,Or.inl rfl,h⟩
        · exact ⟨b,hb,Or.inr rfl,h⟩
      apply legal_of hn
      · intro j
        obtain ⟨x,hx,_,e⟩ := this j
        rw [e]; exact place_lt j.isLt (hσ j) (by unfold Between at hx; omega)
      · intro u v ne
        obtain ⟨x,hx,ex,e⟩ := this u
        obtain ⟨y,hy,ey,f⟩ := this v
        rw [e,f]
        refine ok_same (by unfold Between at hx; omega) (by unfold Between at hy; omega)
          (ok x y hx hy ?_ u v ne)
        unfold Near at *; omega
    · intro j; exact half_place j.isLt (hσ j) (hσ j) la lb rfl
  have up : ∀ d x, Between m x m' → x + d = m' →
      Drift ((bars n A).play (eyes n)) (uni σ x) (uni σ m') := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = m' := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between m (x+1) m' := by unfold Between at *; omega
      exact (one x (x+1) hx hx' (by unfold Near; omega)).join (ih (x+1) hx' (by omega))
  have down : ∀ d x, Between m x m' → x = m' + d →
      Drift ((bars n A).play (eyes n)) (uni σ x) (uni σ m') := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = m' := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between m (x-1) m' := by unfold Between at *; omega
      exact (one x (x-1) hx hx' (by unfold Near; omega)).join (ih (x-1) hx' (by omega))
  have start : Between m m m' := by unfold Between; omega
  by_cases h : m ≤ m'
  · exact up (m'-m) m start (by omega)
  · exact down (m-m') m start (by omega)

/-- While all others call bar `k`, it stands anywhere between the two blocks. -/
theorem run_legal (hn : 0 < n) (hA : ∀ s, A s → s < 2^n) {q σ : Fin n → Nat} {k : Fin n}
    {b c x : Nat} (hc : c < len n) (at' : ∀ l, l ≠ k → q l = place n l.val (σ l) c)
    (two : ∀ l, l ≠ k → Two b (dir n c) (σ l)) (ab : A b) (af : A (flip (dir n c) b))
    (speak : c % 3 = 1) (name : who n c = k.val) (hx : x < size n)
    (hull : Between (sw n k.val b) (x / len n) (sw n k.val (flip (dir n c) b))) :
    (bars n A).Legal (put k x q) := by
  have aσ : ∀ l, l ≠ k → A (σ l) := by
    intro l ne
    rcases two l ne with e | e <;> rw [e] <;> assumption
  have free : ∀ l, l ≠ k → Ok n A l.val k.val (q l) x := by
    intro l ne
    refine Or.inr (Or.inl ?_)
    rw [at' l ne,place_lab hc,place_mode hc]
    have f : Free n A b c k.val x := ⟨⟨ab,af,speak,name⟩,hull⟩
    rcases two l ne with e | e <;> rw [e]
    · exact f
    · exact f.turn
  apply legal_of hn
  · intro j
    by_cases e : j = k
    · subst e; rw [put_same]; exact hx
    · rw [put_other e,at' j e]; exact place_lt j.isLt (hA _ (aσ j e)) hc
  · intro u v ne
    by_cases eu : u = k
    · subst eu
      rw [put_same,put_other ne.symm]
      exact (free v ne.symm).symm
    · rw [put_other eu]
      by_cases ev : v = k
      · subst ev; rw [put_same]; exact free u eu
      · rw [put_other ev,at' u eu,at' v ev]
        exact ok_same hc hc (same_two (two u eu) (two v ev) (aσ u eu) (aσ v ev)
          (by unfold Near; omega) rfl rfl)

theorem between_div {x y b c k : Nat} (h : Between x y (place n k b c)) (hc : c < len n)
    (hn : 0 < n) : Between (x / len n) (y / len n) (sw n k b) := by
  rw [← place_blk (n := n) (j := k) (s := b) hc]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨Nat.div_le_div_right h1,Nat.div_le_div_right h2⟩
  · exact Or.inr ⟨Nat.div_le_div_right h1,Nat.div_le_div_right h2⟩

theorem same_self {s m : Nat} (h : A s) : Same n A s m s m :=
  ⟨h,h,by unfold Near; omega,Or.inl rfl⟩

/-- Two bars that agree with a third and with each other may take over its mode. -/
theorem center {s m t l u k x y : Nat} (ht : Same n A s m t l) (hu : Same n A s m u k)
    (tu : Same n A t l u k) (hx : x = l ∨ x = m) (hy : y = k ∨ y = m) : Same n A t x u y where
  left := tu.left
  right := tu.right
  near := by
    have := ht.near; have := hu.near; have := tu.near
    unfold Near at *; omega
  link := by
    rcases tu.link with e | ⟨d,e⟩
    · exact Or.inl e
    · refine Or.inr ?_
      have : dir n m = dir n l := by
        rcases ht.link with f | f
        · rcases hu.link with g | g
          · exact absurd (e.symm.trans (g.symm.trans f)) (flip_ne _ _)
          · exact g.1.trans d.symm
        · exact f.1
      have dx : dir n x = dir n l := by rcases hx with h | h <;> rw [h]; exact this
      have dy : dir n y = dir n l := by
        rcases hy with h | h
        · rw [h]; exact d.symm
        · rw [h]; exact this
      exact ⟨dx.trans dy.symm,by rw [dx]; exact e⟩

/-- Every legal pose drifts to a uniform one. -/
theorem to_uniform (hn : 4 ≤ n) (hA : ∀ s, A s → s < 2^n) {p : Fin n → Nat}
    (lp : (bars n A).Legal p) : ∃ (σ : Fin n → Nat) (m : Nat), m < len n ∧
      (∀ j, A (σ j)) ∧ (∀ u v, u ≠ v → Same n A (σ u) m (σ v) m) ∧
      Drift ((bars n A).play (eyes n)) p (uni σ m) := by
  have pos : 0 < n := by omega
  have small := low pos lp
  have modes : ∀ j : Fin n, Mo p j < len n := fun j => mode_lt pos _
  rcases one_runner hn lp with all | ⟨k,j,jk,f,others⟩
  · let z : Fin n := ⟨0,pos⟩
    have aL : ∀ j, A (L p j) := by
      intro j
      obtain ⟨d,dj,_,_⟩ := fourth hn j j j
      exact (all d j dj).right
    have base : ∀ j, Same n A (L p z) (Mo p z) (L p j) (Mo p j) := by
      intro j
      by_cases e : z = j
      · subst e; exact same_self (aL _)
      · exact all z j e
    refine ⟨L p,Mo p z,modes z,aL,?_,?_⟩
    · intro u v ne
      exact center (base u) (base v) (all u v ne) (Or.inr rfl) (Or.inr rfl)
    · have eta : ∀ j, p j = place n j.val (L p j) (Mo p j) := fun j => (place_eta _ _ _).symm
      apply shift
      · intro j
        have h : Near (p j) (place n j.val (L p j) (Mo p z)) := by
          have := near_place (n := n) (j := j.val) (s := L p j) (base j).symm.near
          rwa [← eta j] at this
        exact h
      · intro r hr
        have : ∀ j, ∃ x, (x = Mo p j ∨ x = Mo p z) ∧ r j = place n j.val (L p j) x := by
          intro j
          rcases hr j with h | h
          · exact ⟨_,Or.inl rfl,h.trans (eta j)⟩
          · exact ⟨_,Or.inr rfl,h⟩
        have bound : ∀ j x, (x = Mo p j ∨ x = Mo p z) → x < len n := by
          intro j x h; rcases h with h | h <;> rw [h] <;> exact modes _
        apply legal_of pos
        · intro j
          obtain ⟨x,hx,e⟩ := this j
          rw [e]; exact place_lt j.isLt (hA _ (aL j)) (bound j x hx)
        · intro u v ne
          obtain ⟨x,hx,e⟩ := this u
          obtain ⟨y,hy,g⟩ := this v
          rw [e,g]
          exact ok_same (bound u x hx) (bound v y hy) (center (base u) (base v) (all u v ne) hx hy)
      · intro j
        refine half_iff j.isLt (small j) (place_lt j.isLt (hA _ (aL j)) (modes z)) ?_
        show (L p j).testBit _ = _
        rw [show lab n j.val (uni (L p) (Mo p z) j) = L p j from place_lab (modes z)]
  · -- bar `j` calls the runner `k`
    have ab : A (L p j) := f.call.left
    have af : A (flip (dir n (Mo p j)) (L p j)) := f.call.right
    have hm : Mo p j < len n := modes j
    have base : ∀ l, l ≠ k → Same n A (L p j) (Mo p j) (L p l) (Mo p l) := by
      intro l lk
      by_cases e : j = l
      · subst e; exact same_self ab
      · exact others j l e jk lk
    have aL : ∀ l, l ≠ k → A (L p l) := fun l lk => (base l lk).right
    have two : ∀ l, l ≠ k → Two (L p j) (dir n (Mo p j)) (L p l) := by
      intro l lk
      rcases (base l lk).link with e | e
      · exact Or.inl e.symm
      · exact Or.inr e.2
    have eta : ∀ l, p l = place n l.val (L p l) (Mo p l) := fun l => (place_eta _ _ _).symm
    -- the side on which the runner stands
    obtain ⟨t,tt,half⟩ : ∃ t, Two (L p j) (dir n (Mo p j)) t ∧
        (L p k).testBit k.val = t.testBit k.val := by
      apply Classical.byContradiction
      intro none
      have h1 : (L p k).testBit k.val ≠ (L p j).testBit k.val :=
        fun e => none ⟨_,Or.inl rfl,e⟩
      have h2 : (L p k).testBit k.val ≠ (flip (dir n (Mo p j)) (L p j)).testBit k.val :=
        fun e => none ⟨_,Or.inr rfl,e⟩
      have g1 := sw_lt k.isLt (hA _ ab)
      have g2 := sw_lt k.isLt (hA _ af)
      have g3 := blk_lt (small k)
      have e1 := high pos g1
      have e2 := high pos g2
      have e3 := high pos g3
      rw [sw_bit] at e1 e2
      have e4 : (L p k).testBit k.val = ((p k) / len n).testBit (n-1) := by
        show (sw n k.val _).testBit _ = _
        rw [sw_bit,if_pos rfl]
      have b1 : (L p j).testBit k.val = decide (2^(n-1) ≤ sw n k.val (L p j)) := by
        rw [← e1]
        by_cases c : n-1 = k.val
        · rw [if_pos c,c]
        · rw [if_neg c,if_pos rfl]
      have b2 : (flip (dir n (Mo p j)) (L p j)).testBit k.val =
          decide (2^(n-1) ≤ sw n k.val (flip (dir n (Mo p j)) (L p j))) := by
        rw [← e2]
        by_cases c : n-1 = k.val
        · rw [if_pos c,c]
        · rw [if_neg c,if_pos rfl]
      rw [e4,e3] at h1 h2
      rw [b1] at h1
      rw [b2] at h2
      have hull := f.hull
      simp only [ne_eq,decide_eq_decide] at h1 h2
      unfold Between at hull
      omega
    have at' : A t := by rcases tt with e | e <;> rw [e] <;> assumption
    let q : Fin n → Nat := fun l => if l = k then p k else place n l.val (L p l) (Mo p j)
    have qk : q k = p k := if_pos rfl
    have ql : ∀ l, l ≠ k → q l = place n l.val (L p l) (Mo p j) := fun l lk => if_neg lk
    let σ : Fin n → Nat := fun l => if l = k then t else L p l
    have σk : σ k = t := if_pos rfl
    have σl : ∀ l, l ≠ k → σ l = L p l := fun l lk => if_neg lk
    have twoσ : ∀ l, Two (L p j) (dir n (Mo p j)) (σ l) := by
      intro l
      by_cases e : l = k
      · subst e; rw [σk]; exact tt
      · rw [σl l e]; exact two l e
    have aσ : ∀ l, A (σ l) := by
      intro l
      rcases twoσ l with e | e <;> rw [e] <;> assumption
    have first : Drift ((bars n A).play (eyes n)) p q := by
      apply shift
      · intro l
        by_cases e : l = k
        · subst e; rw [qk]; unfold Near; omega
        · rw [ql l e]
          have := near_place (n := n) (j := l.val) (s := L p l) (base l e).symm.near
          rwa [← eta l] at this
      · intro r hr
        have rk : r k = p k := by
          rcases hr k with h | h
          · exact h
          · exact h.trans qk
        have rl : ∀ l, l ≠ k → ∃ x, (x = Mo p l ∨ x = Mo p j) ∧
            r l = place n l.val (L p l) x := by
          intro l lk
          rcases hr l with h | h
          · exact ⟨_,Or.inl rfl,h.trans (eta l)⟩
          · exact ⟨_,Or.inr rfl,h.trans (ql l lk)⟩
        have bound : ∀ l x, (x = Mo p l ∨ x = Mo p j) → x < len n := by
          intro l x h; rcases h with h | h <;> rw [h] <;> exact modes _
        have free : ∀ l, l ≠ k → Ok n A l.val k.val (r l) (r k) := by
          intro l lk
          rw [rk]
          rcases hr l with h | h
          · rw [h]; exact lp.fit l k lk
          · rw [h,ql l lk]
            refine Or.inr (Or.inl ?_)
            rw [place_lab hm,place_mode hm]
            rcases two l lk with e | e <;> rw [e]
            · exact f
            · exact f.turn
        apply legal_of pos
        · intro l
          by_cases e : l = k
          · subst e; rw [rk]; exact small _
          · obtain ⟨x,hx,g⟩ := rl l e
            rw [g]; exact place_lt l.isLt (hA _ (aL l e)) (bound l x hx)
        · intro u v ne
          by_cases eu : u = k
          · subst eu; exact (free v ne.symm).symm
          · by_cases ev : v = k
            · subst ev; exact free u eu
            · obtain ⟨x,hx,g⟩ := rl u eu
              obtain ⟨y,hy,h⟩ := rl v ev
              rw [g,h]
              exact ok_same (bound u x hx) (bound v y hy)
                (center (base u eu) (base v ev) (others u v ne eu ev) hx hy)
      · intro l
        by_cases e : l = k
        · subst e; rw [qk]
        · rw [ql l e]
          refine half_iff l.isLt (small l) (place_lt l.isLt (hA _ (aL l e)) hm) ?_
          rw [place_lab hm]
    have second : Drift ((bars n A).play (eyes n)) q (put k (place n k.val t (Mo p j)) q) := by
      have hy := place_lt (n := n) k.isLt (hA _ at') hm
      apply travel
      · intro x hx
        rw [qk] at hx
        refine run_legal pos hA (b := L p j) hm ql two ab af f.call.speak f.call.name ?_ ?_
        · have := small k; unfold Between at hx; omega
        · refine Between.sub (between_div hx hm pos) f.hull ?_
          rcases tt with e | e <;> rw [e] <;> unfold Between <;> omega
      · rw [qk]
        refine half_iff k.isLt (small k) hy ?_
        rw [place_lab hm]; exact half
    have last : put k (place n k.val t (Mo p j)) q = uni σ (Mo p j) := by
      funext l
      by_cases e : l = k
      · subst e; rw [put_same]; show _ = place n _ (σ l) _; rw [σk]
      · rw [put_other e,ql l e]; show _ = place n _ (σ l) _; rw [σl l e]
    refine ⟨σ,Mo p j,hm,aσ,?_,first.join (last ▸ second)⟩
    intro u v _
    exact same_two (twoσ u) (twoσ v) (aσ u) (aσ v) (by unfold Near; omega) rfl rfl

/-! ## The reading of a uniform pose -/

def word (n s : Nat) : Fin n → Bool := fun j => s.testBit j.val

theorem uni_read {σ : Fin n → Nat} {m : Nat} (hm : m < len n) (hσ : ∀ j, σ j < 2^n) :
    (eyes n).read (uni σ m) = fun j => (σ j).testBit j.val := by
  funext j
  show decide (cut n ≤ place n j.val (σ j) m) = _
  rw [← lab_read j.isLt (place_lt j.isLt (hσ j) hm),place_lab hm]

/-- A uniform pose shows an allowed setting `a`, and every bar names `a` or its neighbor. -/
theorem uni_setting {σ : Fin n → Nat} {m : Nat} (hm : m < len n) (aσ : ∀ j, A (σ j))
    (same : ∀ u v, u ≠ v → Same n A (σ u) m (σ v) m) :
    ∃ a, A a ∧ (∀ j, Two a (dir n m) (σ j)) ∧ ∀ j, (σ j).testBit j.val = a.testBit j.val := by
  let i : Fin n := ⟨dir n m,dir_lt hm⟩
  have two : ∀ j, Two (σ i) (dir n m) (σ j) := by
    intro j
    by_cases e : i = j
    · subst e; exact Or.inl rfl
    · rcases (same i j e).link with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.2
  refine ⟨σ i,aσ i,two,?_⟩
  intro j
  by_cases e : j = i
  · rw [e]
  · rcases two j with h | h <;> rw [h]
    rw [flip_bit,if_neg (fun h => e (Fin.ext h))]

/-- Within one setting all uniform poses lead to one pose. -/
theorem to_rest (hn : 0 < n) (hA : ∀ s, A s → s < 2^n) {a i : Nat} (aa : A a)
    (hi : i < n) : ∀ (l : List (Fin n)) (σ : Fin n → Nat) (m : Nat), m < len n → dir n m = i →
      (∀ j, A (σ j)) → (∀ j, Two a i (σ j)) → (∀ j, (σ j).testBit j.val = a.testBit j.val) →
      (∀ j, σ j = a ∨ j ∈ l) →
      Drift ((bars n A).play (eyes n)) (uni σ m) (uni (fun _ => a) 0) := by
  intro l
  induction l with
  | nil =>
    intro σ m hm _ _ _ _ h
    have : σ = fun _ => a := funext fun j => (h j).elim id (fun m => nomatch m)
    subst this
    exact retune hn (fun _ => hA a aa) hm (len_pos hn)
      (fun x y _ _ near u v _ => ⟨aa,aa,near,Or.inl rfl⟩)
  | cons k l ih =>
    intro σ m hm dm aσ two half h
    by_cases e : σ k = a
    · refine ih σ m hm dm aσ two half ?_
      intro j
      rcases h j with g | g
      · exact Or.inl g
      · cases g with
        | head => exact Or.inl e
        | tail _ g => exact Or.inr g
    · have fk : σ k = flip i a := (two k).elim (fun g => absurd g e) id
      have af : A (flip i a) := fk ▸ aσ k
      have hc : cen n i k.val < len n := cen_lt hi k.isLt
      have dc : dir n (cen n i k.val) = i := cen_dir k.isLt
      have inside : ∀ x, Between m x (cen n i k.val) → dir n x = i := by
        intro x hx
        rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · have := dir_mono (n := n) h1; have := dir_mono (n := n) h2; omega
        · have := dir_mono (n := n) h1; have := dir_mono (n := n) h2; omega
      have tune := retune (A := A) hn (fun j => hA _ (aσ j)) hm hc (fun x y hx hy near u v _ =>
        same_two (two u) (two v) (aσ u) (aσ v) near (inside x hx) (inside y hy))
      refine tune.join ?_
      have go : Drift ((bars n A).play (eyes n)) (uni σ (cen n i k.val))
          (put k (place n k.val a (cen n i k.val)) (uni σ (cen n i k.val))) := by
        apply travel
        · intro x hx
          have s1 := place_lt (n := n) k.isLt (hA _ (aσ k)) hc
          have s2 := place_lt (n := n) k.isLt (hA _ aa) hc
          refine run_legal hn hA (σ := σ) (b := a) hc (fun _ _ => rfl)
            (fun j _ => by rw [dc]; exact two j) aa (by rw [dc]; exact af) (cen_mod _ _ _)
            (cen_who k.isLt) ?_ ?_
          · unfold Between uni at hx; omega
          · have := between_div hx hc hn
            rw [show uni σ (cen n i k.val) k / len n = sw n k.val (σ k) from place_blk hc,fk] at this
            rw [dc]; exact this.swap
        · exact half_place k.isLt (hA _ (aσ k)) (hA _ aa) hc hc (half k)
      refine go.join ?_
      let τ : Fin n → Nat := fun j => if j = k then a else σ j
      have τk : τ k = a := if_pos rfl
      have τj : ∀ j, j ≠ k → τ j = σ j := fun j ne => if_neg ne
      have eq : put k (place n k.val a (cen n i k.val)) (uni σ (cen n i k.val)) =
          uni τ (cen n i k.val) := by
        funext j
        by_cases e : j = k
        · subst e; rw [put_same]; show _ = place n _ (τ j) _; rw [τk]
        · rw [put_other e]; show place n _ (σ j) _ = place n _ (τ j) _; rw [τj j e]
      rw [eq]
      apply ih τ _ hc dc
      · intro j
        by_cases e : j = k
        · subst e; rw [τk]; exact aa
        · rw [τj j e]; exact aσ j
      · intro j
        by_cases e : j = k
        · subst e; rw [τk]; exact Or.inl rfl
        · rw [τj j e]; exact two j
      · intro j
        by_cases e : j = k
        · subst e; rw [τk]
        · rw [τj j e]; exact half j
      · intro j
        by_cases e : j = k
        · subst e; exact Or.inl τk
        · rw [τj j e]
          rcases h j with g | g
          · exact Or.inl g
          · cases g with
            | head => exact absurd rfl e
            | tail _ g => exact Or.inr g

theorem drift_read {M : Machine (Fin n)} {p q : Fin n → Nat}
    (h : Drift (M.play (eyes n)) p q) : (eyes n).read p = (eyes n).read q := by
  induction h with
  | stop => rfl
  | step k _ ih => exact k.2.2.2.trans ih

/-- Every legal pose drifts to the rest pose of an allowed setting. -/
theorem settle (hn : 4 ≤ n) (hA : ∀ s, A s → s < 2^n) {p : Fin n → Nat}
    (lp : (bars n A).Legal p) : ∃ a, A a ∧ (eyes n).read p = word n a ∧
      Drift ((bars n A).play (eyes n)) p (uni (fun _ => a) 0) := by
  have pos : 0 < n := by omega
  obtain ⟨σ,m,hm,aσ,same,d⟩ := to_uniform hn hA lp
  obtain ⟨a,aa,two,half⟩ := uni_setting hm aσ same
  have d' := d.join (to_rest pos hA aa (dir_lt hm) (every n) σ m hm rfl aσ two half
    (fun j => Or.inr (mem_every j)))
  refine ⟨a,aa,?_,d'⟩
  rw [drift_read d',uni_read (len_pos pos) (fun _ => hA a aa)]
  rfl

theorem word_inj {a b : Nat} (ha : a < 2^n) (hb : b < 2^n) (h : word n a = word n b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < n
  · exact congrFun h ⟨x,hx⟩
  · have le : 2^n ≤ 2^x := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

/-- The number with the given bits. -/
def code (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => code g k ^^^ (if g k then 2^k else 0)

theorem code_bit (g : Nat → Bool) (k x : Nat) :
    (code g k).testBit x = (decide (x < k) && g x) := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    unfold code
    rw [Nat.testBit_xor,ih]
    by_cases e : k = x
    · subst e
      have : k < k+1 := by omega
      cases h : g k <;> simp [h]
    · have a : (if g k then 2^k else 0).testBit x = false := by
        split
        · exact Nat.testBit_two_pow_of_ne e
        · exact Nat.zero_testBit x
      have b : decide (x < k+1) = decide (x < k) := by
        simp only [decide_eq_decide]; omega
      rw [a,b]; simp

theorem word_onto (s : Fin n → Bool) : ∃ a, a < 2^n ∧ word n a = s := by
  let g : Nat → Bool := fun x => if h : x < n then s ⟨x,h⟩ else false
  refine ⟨code g n,?_,?_⟩
  · apply Nat.lt_pow_two_of_testBit
    intro x hx
    rw [code_bit]; simp; omega
  · funext j
    show (code g n).testBit j.val = _
    rw [code_bit]
    have : j.val < n := j.isLt
    simp [g,this]

/-- The bar `v` crosses its cut. -/
theorem cross (hn : 0 < n) (hA : ∀ s, A s → s < 2^n) {a : Nat} {v : Fin n} (aa : A a)
    (af : A (flip v.val a)) (off : a.testBit v.val = false) {x : Nat}
    (hx : x + 1 = cut n ∨ x = cut n) :
    (bars n A).Legal (put v x (uni (fun _ => a) (cen n v.val v.val))) := by
  have hc : cen n v.val v.val < len n := cen_lt v.isLt v.isLt
  have dc : dir n (cen n v.val v.val) = v.val := cen_dir v.isLt
  have g1 := sw_lt v.isLt (hA _ aa)
  have g2 := sw_lt v.isLt (hA _ af)
  have e1 := high hn g1
  have e2 := high hn g2
  have b1 : sw n v.val a < 2^(n-1) := by
    have : (sw n v.val a).testBit (n-1) = a.testBit v.val := by
      rw [sw_bit]
      by_cases c : n-1 = v.val
      · rw [if_pos c,c]
      · rw [if_neg c,if_pos rfl]
    rw [this,off] at e1
    have := e1.symm
    simp at this; exact this
  have b2 : 2^(n-1) ≤ sw n v.val (flip v.val a) := by
    have : (sw n v.val (flip v.val a)).testBit (n-1) = (flip v.val a).testBit v.val := by
      rw [sw_bit]
      by_cases c : n-1 = v.val
      · rw [if_pos c,c]
      · rw [if_neg c,if_pos rfl]
    rw [this,flip_bit,if_pos rfl,off] at e2
    have := e2.symm
    simp at this; exact this
  have lp := len_pos hn
  have cs : cut n < size n := by
    unfold cut size
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) lp
  refine run_legal hn hA (σ := fun _ => a) (b := a) hc (fun _ _ => rfl) (fun _ _ => Or.inl rfl) aa
    (by rw [dc]; exact af) (cen_mod _ _ _) (cen_who v.isLt) (by omega) ?_
  rw [dc]
  refine Or.inl ⟨?_,?_⟩
  · rw [Nat.le_div_iff_mul_le lp]
    have : (sw n v.val a + 1) * len n ≤ 2^(n-1) * len n := Nat.mul_le_mul_right _ b1
    rw [Nat.add_mul] at this
    unfold cut at hx
    rw [Nat.mul_comm (len n)] at hx
    omega
  · refine Nat.le_trans ?_ b2
    have : x / len n ≤ cut n / len n := Nat.div_le_div_right (by omega)
    unfold cut at this
    rwa [Nat.mul_div_cancel_left _ lp] at this

/-- The machine is exact. -/
theorem bars_exact (hn : 4 ≤ n) (R : (Fin n → Bool) → Prop) :
    Realizes (bars n fun s => s < 2^n ∧ R (word n s)) (eyes n) R := by
  have pos : 0 < n := by omega
  have hA : ∀ s, (fun s => s < 2^n ∧ R (word n s)) s → s < 2^n := fun s h => h.1
  refine realizes ?_ ?_ ?_ (exits_up ?_)
  · intro p lp
    obtain ⟨a,aa,e,_⟩ := settle hn hA lp
    rw [e]; exact aa.2
  · intro s hs
    obtain ⟨a,ha,e⟩ := word_onto s
    subst e
    refine ⟨uni (fun _ => a) 0,?_,uni_read (len_pos pos) (fun _ => ha)⟩
    apply legal_of pos
    · intro j; exact place_lt j.isLt ha (len_pos pos)
    · intro u v _; exact ok_same (len_pos pos) (len_pos pos) (same_self ⟨ha,hs⟩)
  · intro p q lp lq e
    obtain ⟨a,aa,ea,da⟩ := settle hn hA lp
    obtain ⟨b,ab,eb,db⟩ := settle hn hA lq
    have : a = b := word_inj aa.1 ab.1 (ea.symm.trans (e.trans eb))
    subst this
    exact da.join (drift_back db)
  · intro s t v hs ht f off
    obtain ⟨a,ha,e⟩ := word_onto s
    subst e
    have et : word n (flip v.val a) = t := by
      funext j
      show (flip v.val a).testBit j.val = t j
      rw [flip_bit]
      by_cases e : j = v
      · subst e
        rw [if_pos rfl]
        have h := f.1
        have o : a.testBit j.val = false := off
        have h' : t j ≠ false := fun g => h (g.trans off.symm)
        rw [o]; cases g : t j
        · exact absurd g h'
        · rfl
      · rw [if_neg (fun h => e (Fin.ext h))]
        exact (f.2 j e).symm
    have hb := flip_lt v.isLt ha
    have off' : a.testBit v.val = false := off
    have cp : 0 < cut n := Nat.mul_pos (len_pos pos) (Nat.pos_pow_of_pos _ (by omega))
    have rest : ∀ x j, j ≠ v →
        decide (cut n ≤ put v x (uni (fun _ => a) (cen n v.val v.val)) j) = word n a j := by
      intro x j ne
      rw [put_other ne]
      have := lab_read (n := n) j.isLt (place_lt j.isLt ha (cen_lt (n := n) v.isLt v.isLt))
      rw [place_lab (cen_lt v.isLt v.isLt)] at this
      exact this.symm
    refine ⟨put v (cut n - 1) (uni (fun _ => a) (cen n v.val v.val)),
      put v (cut n) (uni (fun _ => a) (cen n v.val v.val)),
      cross pos hA ⟨ha,hs⟩ ⟨hb,et.symm ▸ ht⟩ off' (Or.inl (by omega)),
      cross pos hA ⟨ha,hs⟩ ⟨hb,et.symm ▸ ht⟩ off' (Or.inr rfl),?_,?_,
      put_slide (Or.inl (by omega)) _⟩
    · funext j
      show decide (cut n ≤ put v _ _ j) = _
      by_cases e : j = v
      · subst e; rw [put_same,off]
        simp; omega
      · exact rest _ j e
    · funext j
      show decide (cut n ≤ put v _ _ j) = _
      by_cases e : j = v
      · subst e; rw [put_same]
        have h' : t j ≠ false := fun g => f.1 (g.trans off.symm)
        cases g : t j
        · exact absurd g h'
        · simp
      · rw [rest _ j e]; exact (f.2 j e).symm

end
end EveryRuleBars
