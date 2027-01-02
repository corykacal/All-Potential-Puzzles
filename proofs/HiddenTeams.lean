import PairGates
import HiddenThirds
import ArrowChain
/-!
Two thirds of k hidden bars are enough. For every k at least three there is an exact machine for
"at least one of k switches is on" with switches of two positions and 2k/3 hidden bars, rounded
up. Together with HiddenThirds this is the exact minimum. The machine is the one with two teams
in research/bars/hidden_two_thirds.md. Hidden bars with even numbers form one team, those with odd
numbers the other.
-/

namespace PairGates

/-! ## One team of hidden bars -/

section
variable {n : Nat} {own push : Nat → Prop} {f : Nat → Nat}

/-- Bar `t` stands at N, its top. -/
def Top (n : Nat) (f : Nat → Nat) (t : Nat) : Prop :=
  (t+1 < n ∧ f t + (2 - t) = 5) ∨ (t+1 = n ∧ f t + (2 - t) = 4)

/-- Position 0 is P and position 1 is E. Above them come the positions of an arrow chain, whose
top is called N here. A bar may stand at N only if its own switch is on, and at P only if the
switch that it shares with a bar of the other team is on. -/
structure Team (n : Nat) (own push : Nat → Prop) (f : Nat → Nat) : Prop where
  size : ∀ t, t < n → f t + (2 - t) ≤ 5 ∧ (t+1 = n → f t + (2 - t) ≤ 4)
  near : ∀ t, t+1 < n → f t + (2 - t) = 4 → f (t+1) + (2 - (t+1)) ≠ 3
  next : ∀ t, t+2 < n → f t + (2 - t) = 4 → f (t+2) ≠ 2
  own : ∀ t, t < n → Top n f t → own t
  push : ∀ t, t < n → f t = 0 → push t

theorem team_put (g : Team n own push f) {t a : Nat}
    (size : a + (2 - t) ≤ 5 ∧ (t+1 = n → a + (2 - t) ≤ 4))
    (h1 : ∀ u, u+1 = t → a + (2 - t) = 3 → f u + (2 - u) ≠ 4)
    (h2 : ∀ u, u+2 = t → a = 2 → f u + (2 - u) ≠ 4)
    (h3 : t+1 < n → a + (2 - t) = 4 → f (t+1) + (2 - (t+1)) ≠ 3)
    (h4 : t+2 < n → a + (2 - t) = 4 → f (t+2) ≠ 2)
    (h5 : (t+1 < n ∧ a + (2 - t) = 5) ∨ (t+1 = n ∧ a + (2 - t) = 4) → own t)
    (h6 : a = 0 → push t) : Team n own push (put t a f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u hu
    by_cases e : u = t
    · subst e; rw [put_same]; exact size
    · rw [put_other e]; exact g.size u hu
  · intro u hu
    by_cases e : u = t
    · subst e; rw [put_same,put_other (by omega)]; exact h3 hu
    · rw [put_other e]
      by_cases e' : u+1 = t
      · rw [e',put_same]; intro x y; exact h1 u e' y x
      · rw [put_other e']; exact g.near u hu
  · intro u hu
    by_cases e : u = t
    · subst e; rw [put_same,put_other (by omega)]; exact h4 hu
    · rw [put_other e]
      by_cases e' : u+2 = t
      · rw [e',put_same]; intro x y; exact h2 u e' y x
      · rw [put_other e']; exact g.next u hu
  · intro u hu
    unfold Top
    by_cases e : u = t
    · subst e; rw [put_same]; exact h5
    · rw [put_other e]; exact g.own u hu
  · intro u hu
    by_cases e : u = t
    · subst e; rw [put_same]; exact h6
    · rw [put_other e]; exact g.push u hu

theorem first {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬P m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases k : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,pm⟩ := k; exact ih m lt pm
    · exact ⟨n,hn,fun m lt pm => k ⟨m,lt,pm⟩⟩

/-- While a team is not all at E, some bar can move one step closer to E. -/
theorem team_step (g : Team n own push f) (no : ∃ t, t < n ∧ f t ≠ 1) :
    ∃ t a, t < n ∧ ((f t = 0 ∧ a = 1) ∨ (2 ≤ f t ∧ f t = a+1)) ∧ Team n own push (put t a f) := by
  by_cases z : ∃ t, t < n ∧ f t = 0
  · obtain ⟨t,ht,e⟩ := z
    refine ⟨t,1,ht,Or.inl ⟨e,rfl⟩,team_put g ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · omega
    · intro u hu h; omega
    · intro u _ h; omega
    · intro _ h; omega
    · intro _ h; omega
    · intro h; omega
    · intro h; omega
  by_cases c : ∃ t, t < n ∧ 2 ≤ f t ∧ ¬Top n f t
  · obtain ⟨t,⟨ht,two,low⟩,least⟩ := first c
    have size := g.size t ht
    have early : ∀ u, u < t → f u + (2 - u) ≠ 4 := by
      intro u hu r
      exact least u hu ⟨by omega,by omega,by unfold Top; omega⟩
    unfold Top at low
    refine ⟨t,f t - 1,ht,Or.inr ⟨two,by omega⟩,team_put g ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · omega
    · intro u hu _; exact early u (by omega)
    · intro u hu _; exact early u (by omega)
    · intro _ h; omega
    · intro _ h; omega
    · intro h; omega
    · intro h; omega
  · obtain ⟨t,ht,ne⟩ := no
    have two : ∀ u, u < n → f u = 1 ∨ Top n f u := by
      intro u hu
      by_cases h : f u = 1
      · exact Or.inl h
      · refine Or.inr (Classical.byContradiction fun k => c ⟨u,hu,?_,k⟩)
        have : f u ≠ 0 := fun h0 => z ⟨u,hu,h0⟩
        omega
    have top := (two t ht).resolve_left ne
    have size := g.size t ht
    have none : ∀ u, u+1 < n → f u + (2 - u) ≠ 4 := by
      intro u hu r
      have := two u (by omega)
      unfold Top at this
      omega
    unfold Top at top
    refine ⟨t,f t - 1,ht,Or.inr ⟨by omega,by omega⟩,team_put g ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · omega
    · intro u hu _; exact none u (by omega)
    · intro u hu _; exact none u (by omega)
    · intro h _ r
      have := two (t+1) h
      unfold Top at this
      omega
    · intro h _ r
      have := two (t+2) h
      unfold Top at this
      omega
    · intro h; omega
    · intro h; omega

theorem team_ones : Team n own push (fun _ => 1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t _; show 1 + (2 - t) ≤ 5 ∧ (_ → 1 + (2 - t) ≤ 4); omega
  · intro t _ _; show 1 + (2 - (t+1)) ≠ 3; omega
  · intro t _ _; show 1 ≠ 2; decide
  · intro t _ h
    have h : (t+1 < n ∧ 1 + (2 - t) = 5) ∨ (t+1 = n ∧ 1 + (2 - t) = 4) := h
    omega
  · intro t _ h; exact absurd h (by decide)

/-- If one bar may stand at N or at P then the team can stand with nobody at E. -/
theorem team_away {b : Nat} (hb : b < n) (h : own b ∨ push b) :
    ∃ F, Team n own push F ∧ ∀ t, t < n → F t ≠ 1 := by
  -- bars before b at R, bars after b at L
  have base : ∀ x, (x + (2 - b) ≤ 5 ∧ (b+1 = n → x + (2 - b) ≤ 4)) → x + (2 - b) ≠ 3 → x ≠ 2 →
      x ≠ 1 → (b+1 < n → x + (2 - b) ≠ 4) →
      ((b+1 < n ∧ x + (2 - b) = 5) ∨ (b+1 = n ∧ x + (2 - b) = 4) → own b) →
      (x = 0 → push b) →
      ∃ F, Team n own push F ∧ ∀ t, t < n → F t ≠ 1 := by
    intro x size h3 h2 h1 h4 ho hp
    let F : Nat → Nat := fun t => if t = b then x else if t < b then 4 - (2 - t) else 3 - (2 - t)
    have at' : F b = x := if_pos rfl
    have before : ∀ t, t < b → F t = 4 - (2 - t) := fun t h => by
      show (if t = b then _ else _) = _
      rw [if_neg (by omega),if_pos h]
    have after : ∀ t, b < t → F t = 3 - (2 - t) := fun t h => by
      show (if t = b then _ else _) = _
      rw [if_neg (by omega),if_neg (by omega)]
    have tri : ∀ t, t < b ∨ t = b ∨ b < t := fun t => by omega
    refine ⟨F,⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro t _
      rcases tri t with c | c | c
      · rw [before t c]; omega
      · rw [c,at']; exact size
      · rw [after t c]; omega
    · intro t ht r
      rcases tri t with c | c | c
      · rcases tri (t+1) with d | d | d
        · rw [before _ d]; omega
        · rw [d,at']; exact h3
        · omega
      · rw [c,at'] at r; exact absurd r (h4 (by omega))
      · rw [after t c] at r; omega
    · intro t _ _
      rcases tri (t+2) with d | d | d
      · rw [before _ d]; omega
      · rw [d,at']; exact h2
      · rw [after _ d]; omega
    · intro t _ r
      unfold Top at r
      rcases tri t with c | c | c
      · rw [before t c] at r; omega
      · rw [c,at'] at r; rw [c]; exact ho r
      · rw [after t c] at r; omega
    · intro t _ r
      rcases tri t with c | c | c
      · rw [before t c] at r; omega
      · rw [c,at'] at r; rw [c]; exact hp r
      · rw [after t c] at r; omega
    · intro t _ r
      rcases tri t with c | c | c
      · rw [before t c] at r; omega
      · rw [c,at'] at r; exact h1 r
      · rw [after t c] at r; omega
  rcases h with h | h
  · by_cases last : b+1 < n
    · exact base (5 - (2 - b)) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => h) (by omega)
    · by_cases z : b = 0
      · -- a team of one bar
        subst z
        refine ⟨fun _ => 2,⟨?_,?_,?_,fun t ht _ => ?_,?_⟩,?_⟩
        · intro t ht; show 2 + (2 - t) ≤ 5 ∧ (_ → 2 + (2 - t) ≤ 4); omega
        · intro t ht; omega
        · intro t ht; omega
        · rw [show t = 0 by omega]; exact h
        · intro t _ h; exact absurd h (by decide)
        · intro t _; show 2 ≠ 1; decide
      · exact base (4 - (2 - b)) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => h) (by omega)
  · exact base 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => h)

/-- Without P and E a team is an arrow chain. -/
theorem team_chain (g : Team n own push f) (high : ∀ t, t < n → 2 ≤ f t) :
    Chain n (fun t => f t - 2) ∧ ∀ t, t < n → Up n (fun t => f t - 2) t → own t := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht
    have := g.size t ht
    have := high t ht
    show f t - 2 + (2 - t) ≤ 3 ∧ (_ → f t - 2 + (2 - t) ≤ 2)
    omega
  · intro t ht
    have a := g.near t ht
    have := high t (by omega)
    have := high (t+1) ht
    show f t - 2 + (2 - t) = 2 → f (t+1) - 2 + (2 - (t+1)) ≠ 1
    intro r z
    exact a (by omega) (by omega)
  · intro t ht
    have a := g.next t ht
    have := high t (by omega)
    have := high (t+2) ht
    show f t - 2 + (2 - t) = 2 → f (t+2) - 2 ≠ 0
    intro r z
    exact a (by omega) (by omega)
  · intro t ht u
    have := high t ht
    have u : (t+1 < n ∧ f t - 2 + (2 - t) = 3) ∨ (t+1 = n ∧ f t - 2 + (2 - t) = 2) := u
    exact g.own t ht (by unfold Top; omega)

theorem chain_team (g : Chain n f) (up : ∀ t, t < n → Up n f t → own t) :
    Team n own push (fun t => f t + 2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    have := g.size t ht
    show f t + 2 + (2 - t) ≤ 5 ∧ (_ → f t + 2 + (2 - t) ≤ 4)
    omega
  · intro t ht
    have a := g.near t ht
    show f t + 2 + (2 - t) = 4 → f (t+1) + 2 + (2 - (t+1)) ≠ 3
    intro r z
    exact a (by omega) (by omega)
  · intro t ht
    have a := g.next t ht
    show f t + 2 + (2 - t) = 4 → f (t+2) + 2 ≠ 2
    intro r z
    exact a (by omega) (by omega)
  · intro t ht u
    have u : (t+1 < n ∧ f t + 2 + (2 - t) = 5) ∨ (t+1 = n ∧ f t + 2 + (2 - t) = 4) := u
    exact up t ht (by unfold Up; omega)
  · intro t _ h; exact absurd h (Nat.succ_ne_zero _)

/-- If no bar may stand at N or P then some bar stands at E. -/
theorem pressed (pos : 0 < n) (g : Team n own push f) (no : ∀ t, t < n → ¬own t ∧ ¬push t) :
    ∃ t, t < n ∧ f t = 1 := by
  apply Classical.byContradiction
  intro none
  have high : ∀ t, t < n → 2 ≤ f t := by
    intro t ht
    have a : f t ≠ 1 := fun h => none ⟨t,ht,h⟩
    have b : f t ≠ 0 := fun h => (no t ht).2 (g.push t ht h)
    omega
  obtain ⟨c,up⟩ := team_chain g high
  obtain ⟨t,ht,u⟩ := chain_sound pos c
  exact (no t ht).1 (up t ht u)

end

/-! ## An exact machine while only some inputs may be on -/

section
variable {I V : Type} {M : Machine I} {d : View V I} {W : V → Bool} {p q : I → Nat}

/-- Steps between legal poses at which only inputs in `W` are on. -/
def held (M : Machine I) (d : View V I) (W : V → Bool) : System (I → Nat) V where
  legal p := M.Legal p ∧ ∀ v, d.read p v = true → W v = true
  quiet p q := (M.Legal p ∧ ∀ v, d.read p v = true → W v = true) ∧
    (M.Legal q ∧ ∀ v, d.read q v = true → W v = true) ∧ ∃ i, Slide i p q
  event _ _ _ := False

theorem hold (h : Drift (M.play d) p q) (w : ∀ v, d.read p v = true → W v = true) :
    Drift (held M d W) p q := by
  induction h with
  | stop => exact .stop _
  | step a _ ih =>
    obtain ⟨lp,lq,m,e⟩ := a
    have w' := w
    rw [e] at w'
    exact .step ⟨⟨lp,w⟩,⟨lq,w'⟩,m⟩ (ih w')

/-- All inputs in `W` can be switched on. -/
theorem raise (h : Realizes M d Some) (l : List V) : ∀ p, (held M d W).legal p →
    ∃ q, (held M d W).legal q ∧ Drift (held M d W) p q ∧
      (∀ v, d.read p v = true → d.read q v = true) ∧
      ∀ v, v ∈ l → W v = true → d.read q v = true := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  induction l with
  | nil => intro p lp; exact ⟨p,lp,.stop p,fun _ h => h,fun _ h => by cases h⟩
  | cons v l ih =>
    intro p lp
    by_cases c : W v = true ∧ d.read p v = false
    · have f : Flip v (d.read p) (fun w => if w = v then true else d.read p w) :=
        ⟨by show (if v = v then true else _) ≠ _; rw [if_pos rfl,c.2]; decide,fun w ne => if_neg ne⟩
      obtain ⟨p1,q1,l1,l2,h1,h2,m⟩ := h.cross (h.sound lp.1) ⟨v,if_pos rfl⟩ f
      have w1 : ∀ w, d.read p1 w = true → W w = true := by rw [h1]; exact lp.2
      have w2 : ∀ w, d.read q1 w = true → W w = true := by
        intro w
        rw [h2]
        by_cases e : w = v
        · intro _; rw [e]; exact c.1
        · show (if w = v then true else _) = true → _
          rw [if_neg e]; exact lp.2 w
      obtain ⟨q,lq,dr,mono,all⟩ := ih q1 ⟨l2,w2⟩
      have keep : ∀ w, d.read p w = true ∨ w = v → d.read q w = true := by
        intro w hw
        apply mono
        rw [h2]
        show (if w = v then true else _) = true
        by_cases e : w = v
        · rw [if_pos e]
        · rw [if_neg e]; exact hw.resolve_right e
      refine ⟨q,lq,(hold (h.joined lp.1 l1 h1.symm) lp.2).join (.step ⟨⟨l1,w1⟩,⟨l2,w2⟩,_,m⟩ dr),
        fun w hw => keep w (Or.inl hw),fun w hw hW => ?_⟩
      cases hw with
      | head => exact keep v (Or.inr rfl)
      | tail _ hw => exact all w hw hW
    · obtain ⟨q,lq,dr,mono,all⟩ := ih p lp
      refine ⟨q,lq,dr,mono,fun w hw hW => ?_⟩
      cases hw with
      | head =>
        apply mono
        cases r : d.read p v with
        | true => rfl
        | false => exact absurd ⟨hW,r⟩ c
      | tail _ hw => exact all w hw hW

/-- The poses at which only inputs in `W` are on are connected. -/
theorem held_joined (h : Realizes M d Some) (l : List V) (all : ∀ v, v ∈ l)
    (lp : (held M d W).legal p) (lq : (held M d W).legal q) : Drift (held M d W) p q := by
  obtain ⟨a,la,da,_,ha⟩ := raise h l p lp
  obtain ⟨b,lb,db,_,hb⟩ := raise h l q lq
  have same : d.read a = d.read b := by
    funext v
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => hb v (all v) (la.2 v h),fun h => ha v (all v) (lb.2 v h)⟩
  exact (da.join (hold (h.joined la.1 lb.1 same) la.2)).join
    (db.back fun k => ⟨k.2.1,k.1,k.2.2.elim fun i m => ⟨i,m.back⟩⟩)

end

/-! ## The machine with two teams -/

section
variable {k m : Nat}

/-- The number of hidden bars below `m` with parity `e`. -/
def half (m e : Nat) : Nat := (m + 1 - e) / 2

theorem half_iff {e t : Nat} (_ : e < 2) : t < half m e ↔ 2*t+e < m := by unfold half; omega

/-- The top position of hidden bar `b`. -/
def peak (m b : Nat) : Nat := if b+2 < m then 5 - (2 - b/2) else 4 - (2 - b/2)

/-- Hidden bar `b` is number `b/2` in the team `b%2`. Two bars of different teams do not both stand
at E. Inside a team the rules of the arrow chain hold. Switch `b` blocks N on hidden bar `b` while
it is off. Switch `m+j` blocks P on bar `j` of both teams while it is off. -/
def arms (k m : Nat) : Machine (Fin k ⊕ Fin m) where
  top
    | .inl _ => 1
    | .inr b => peak m b.val
  ok
    | .inl v, .inr b => fun a x => (x = 0 → m + b.val/2 < k) ∧
        (a = 0 → (v.val = b.val → x ≠ peak m b.val) ∧ (v.val = m + b.val/2 → x ≠ 0))
    | .inr b, .inr c => fun x y => (b.val%2 ≠ c.val%2 → x = 1 → y ≠ 1) ∧
        (b.val%2 = c.val%2 → x + (2 - b.val/2) = 4 →
          (c.val/2 = b.val/2+1 → y + (2 - c.val/2) ≠ 3) ∧ (c.val/2 = b.val/2+2 → y ≠ 2))
    | _, _ => fun _ _ => True

/-- A switch is on at its upper position. -/
def lights (k m : Nat) : View (Fin k) (Fin k ⊕ Fin m) :=
  switches (Fin m) fun _ a => decide (a = 1)

/-- The pose with switches `s` and bar `t` of team `e` at `G e t`. -/
def form (s : Fin k → Bool) (G : Nat → Nat → Nat) : Fin k ⊕ Fin m → Nat
  | .inl v => if s v = true then 1 else 0
  | .inr b => G (b.val%2) (b.val/2)

/-- Bar `t` of team `e` has its own switch on. -/
def Own (s : Fin k → Bool) (e t : Nat) : Prop := tail s (2*t+e) = true

/-- The switch that bar `t` shares with a bar of the other team is on. -/
def Push (m : Nat) (s : Fin k → Bool) (t : Nat) : Prop := tail s (m+t) = true

theorem tail_on {s : Fin k → Bool} {n : Nat} : tail s n = true ↔ ∃ h : n < k, s ⟨n,h⟩ = true := by
  unfold tail
  by_cases h : n < k
  · rw [dif_pos h]; exact ⟨fun a => ⟨h,a⟩,fun a => a.2⟩
  · rw [dif_neg h]; exact ⟨(fun a => by cases a),fun a => absurd a.1 h⟩

/-- The rules for the two teams. -/
structure Fine (m : Nat) (s : Fin k → Bool) (G : Nat → Nat → Nat) : Prop where
  team : ∀ e, e < 2 → Team (half m e) (Own s e) (Push m s) (G e)
  apart : ∀ e, e < 2 → ∀ t u, t < half m e → u < half m (1-e) → G e t = 1 → G (1-e) u ≠ 1

theorem form_read (s : Fin k → Bool) (G : Nat → Nat → Nat) :
    (lights k m).read (form s G) = s := by
  funext v
  have all : ∀ b : Bool, decide ((if b = true then 1 else 0) = 1) = b := by decide
  exact all (s v)

theorem form_legal (pos : 0 < k) (le : m ≤ k) {s : Fin k → Bool} {G : Nat → Nat → Nat} :
    (arms k m).Legal (form s G) ↔ Fine m s G := by
  constructor
  · intro l
    have div : ∀ {t e}, e < 2 → (2*t+e)/2 = t := fun h => by omega
    have mod : ∀ {t e}, e < 2 → (2*t+e)%2 = e := fun h => by omega
    have hidden : ∀ {e e' t u}, e < 2 → e' < 2 → 2*t+e < m → 2*u+e' < m →
        (e ≠ e' ∨ t ≠ u) → (e ≠ e' → G e t = 1 → G e' u ≠ 1) ∧ (e = e' → G e t + (2 - t) = 4 →
          (u = t+1 → G e' u + (2 - u) ≠ 3) ∧ (u = t+2 → G e' u ≠ 2)) := by
      intro e e' t u he he' ht hu ne
      have a := l.fit (.inr ⟨2*t+e,ht⟩) (.inr ⟨2*u+e',hu⟩)
        (fun c => by have := Fin.mk.inj (Sum.inr.inj c); omega)
      have a : ((2*t+e)%2 ≠ (2*u+e')%2 → G ((2*t+e)%2) ((2*t+e)/2) = 1 →
          G ((2*u+e')%2) ((2*u+e')/2) ≠ 1) ∧ ((2*t+e)%2 = (2*u+e')%2 →
          G ((2*t+e)%2) ((2*t+e)/2) + (2 - (2*t+e)/2) = 4 → ((2*u+e')/2 = (2*t+e)/2+1 →
          G ((2*u+e')%2) ((2*u+e')/2) + (2 - (2*u+e')/2) ≠ 3) ∧ ((2*u+e')/2 = (2*t+e)/2+2 →
          G ((2*u+e')%2) ((2*u+e')/2) ≠ 2)) := a
      rwa [div he,div he',mod he,mod he'] at a
    have switch : ∀ {e t}, e < 2 → 2*t+e < m → ∀ v : Fin k, (G e t = 0 → m+t < k) ∧
        ((if s v = true then 1 else 0) = 0 → (v.val = 2*t+e → G e t ≠ peak m (2*t+e)) ∧
          (v.val = m+t → G e t ≠ 0)) := by
      intro e t he ht v
      have a := l.fit (.inl v) (.inr ⟨2*t+e,ht⟩) (fun c => by cases c)
      have a : (G ((2*t+e)%2) ((2*t+e)/2) = 0 → m+(2*t+e)/2 < k) ∧
        ((if s v = true then 1 else 0) = 0 →
          (v.val = 2*t+e → G ((2*t+e)%2) ((2*t+e)/2) ≠ peak m (2*t+e)) ∧
          (v.val = m+(2*t+e)/2 → G ((2*t+e)%2) ((2*t+e)/2) ≠ 0)) := a
      rwa [div he,mod he] at a
    have height : ∀ {e t}, e < 2 → 2*t+e < m →
        peak m (2*t+e) = if t+1 < half m e then 5 - (2 - t) else 4 - (2 - t) := by
      intro e t he _
      unfold peak
      rw [div he]
      by_cases c : t+1 < half m e
      · rw [if_pos c,if_pos (by have := (half_iff he).mp c; omega)]
      · rw [if_neg c,if_neg (fun h => c ((half_iff he).mpr (by omega)))]
    refine ⟨fun e he => ⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro t ht
      have ht' := (half_iff he).mp ht
      have a := l.low (.inr ⟨2*t+e,ht'⟩)
      have a : G ((2*t+e)%2) ((2*t+e)/2) ≤ peak m (2*t+e) := a
      rw [div he,mod he,height he ht'] at a
      split at a <;> omega
    · intro t ht r
      exact ((hidden he he ((half_iff he).mp (by omega)) ((half_iff he).mp ht)
        (Or.inr (by omega))).2 rfl r).1 rfl
    · intro t ht r
      exact ((hidden he he ((half_iff he).mp (by omega)) ((half_iff he).mp ht)
        (Or.inr (by omega))).2 rfl r).2 rfl
    · intro t ht top
      have ht' := (half_iff he).mp ht
      refine tail_on.mpr ⟨by omega,?_⟩
      apply Classical.byContradiction
      intro off
      refine (((switch he ht' ⟨2*t+e,by omega⟩).2 (if_neg off)).1 rfl) ?_
      rw [height he ht']
      unfold Top at top
      split <;> omega
    · intro t ht z
      have ht' := (half_iff he).mp ht
      have lt := (switch he ht' ⟨0,pos⟩).1 z
      refine tail_on.mpr ⟨lt,?_⟩
      apply Classical.byContradiction
      intro off
      exact ((switch he ht' ⟨m+t,lt⟩).2 (if_neg off)).2 rfl z
    · intro e he t u ht hu
      exact (hidden he (by omega) ((half_iff he).mp ht) ((half_iff (by omega)).mp hu)
        (Or.inl (by omega))).1 (by omega)
  · intro g
    have place : ∀ b : Fin m, b.val%2 < 2 ∧ b.val/2 < half m (b.val%2) ∧
        2*(b.val/2) + b.val%2 = b.val := by
      intro b
      have h2 : b.val%2 < 2 := Nat.mod_lt _ (by decide)
      have eq : 2*(b.val/2) + b.val%2 = b.val := by omega
      exact ⟨h2,(half_iff h2).mpr (by rw [eq]; exact b.isLt),eq⟩
    refine ⟨?_,?_⟩
    · intro i
      cases i with
      | inl v => show (if s v = true then 1 else 0) ≤ 1; split <;> decide
      | inr b =>
        obtain ⟨h2,lt,_⟩ := place b
        have size := (g.team _ h2).size _ lt
        show G (b.val%2) (b.val/2) ≤ peak m b.val
        have next := half_iff (m := m) (t := b.val/2+1) h2
        unfold peak
        split <;> omega
    · intro i j ne
      cases i with
      | inl v => cases j with
        | inl w => exact trivial
        | inr b =>
          obtain ⟨h2,lt,eq⟩ := place b
          have g' := g.team _ h2
          show (G (b.val%2) (b.val/2) = 0 → m + b.val/2 < k) ∧ ((if s v = true then 1 else 0) = 0 →
            (v.val = b.val → G (b.val%2) (b.val/2) ≠ peak m b.val) ∧
            (v.val = m + b.val/2 → G (b.val%2) (b.val/2) ≠ 0))
          have off : (if s v = true then 1 else 0) = 0 → s v ≠ true := by
            intro h on; rw [if_pos on] at h; cases h
          refine ⟨fun z => (tail_on.mp (g'.push _ lt z)).1,fun h => ⟨fun e r => ?_,fun e r => ?_⟩⟩
          · have next := half_iff (m := m) (t := b.val/2+1) h2
            have top : Top (half m (b.val%2)) (G (b.val%2)) (b.val/2) := by
              unfold peak at r
              unfold Top
              split at r <;> omega
            have own : tail s (2*(b.val/2) + b.val%2) = true := g'.own _ lt top
            rw [eq,← e,tail_fin] at own
            exact off h own
          · have push : tail s (m + b.val/2) = true := g'.push _ lt r
            rw [← e,tail_fin] at push
            exact off h push
      | inr b => cases j with
        | inl w => exact trivial
        | inr c =>
          obtain ⟨h2,lt,_⟩ := place b
          obtain ⟨h2',lt',eq'⟩ := place c
          show (b.val%2 ≠ c.val%2 → G (b.val%2) (b.val/2) = 1 → G (c.val%2) (c.val/2) ≠ 1) ∧
            (b.val%2 = c.val%2 → G (b.val%2) (b.val/2) + (2 - b.val/2) = 4 →
              (c.val/2 = b.val/2+1 → G (c.val%2) (c.val/2) + (2 - c.val/2) ≠ 3) ∧
              (c.val/2 = b.val/2+2 → G (c.val%2) (c.val/2) ≠ 2))
          refine ⟨fun ne x => ?_,fun e r => ⟨fun z => ?_,fun z => ?_⟩⟩
          · have o : c.val%2 = 1 - b.val%2 := by omega
            rw [o] at lt' ⊢
            exact g.apart _ h2 _ _ lt lt' x
          · rw [← e,z] at lt' ⊢
            exact (g.team _ h2).near _ lt' r
          · rw [← e,z] at lt' ⊢
            exact (g.team _ h2).next _ lt' r

/-- Only the places inside the teams matter. -/
theorem form_congr {s : Fin k → Bool} {G G' : Nat → Nat → Nat}
    (h : ∀ e, e < 2 → ∀ t, t < half m e → G e t = G' e t) :
    (form s G : Fin k ⊕ Fin m → Nat) = form s G' := by
  funext i
  cases i with
  | inl v => rfl
  | inr b =>
    have h2 : b.val%2 < 2 := Nat.mod_lt _ (by decide)
    exact h _ h2 _ ((half_iff h2).mpr (by have := b.isLt; omega))

/-- Every legal pose has this form. -/
theorem form_self {p : Fin k ⊕ Fin m → Nat} (lp : (arms k m).Legal p) :
    ∃ G, p = form ((lights k m).read p) G := by
  refine ⟨fun e t => nth (fun b : Fin m => p (.inr b)) (2*t+e),?_⟩
  funext i
  cases i with
  | inl v =>
    have a : p (.inl v) ≤ 1 := lp.low (.inl v)
    show p (.inl v) = if decide (p (.inl v) = 1) = true then 1 else 0
    by_cases h : p (.inl v) = 1
    · rw [if_pos (decide_eq_true h)]; exact h
    · rw [if_neg (by simp [h])]; omega
  | inr b =>
    show p (.inr b) = nth (fun b : Fin m => p (.inr b)) (2*(b.val/2) + b.val%2)
    rw [show 2*(b.val/2) + b.val%2 = b.val by omega,nth_fin]

/-- Team `e` is replaced by `F`. -/
def alter (e : Nat) (F : Nat → Nat) (G : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun e' => if e' = e then F else G e'

theorem alter_same (e : Nat) (F : Nat → Nat) (G : Nat → Nat → Nat) : alter e F G e = F := if_pos rfl

theorem alter_other {e e' : Nat} (h : e' ≠ e) (F : Nat → Nat) (G : Nat → Nat → Nat) :
    alter e F G e' = G e' := if_neg h

variable {s : Fin k → Bool} {G : Nat → Nat → Nat} {e : Nat}

/-- Nobody in the team stands at E. -/
def Away (n : Nat) (f : Nat → Nat) : Prop := ∀ t, t < n → f t ≠ 1

theorem alter_fine (he : e < 2) (g : Fine m s G) {F : Nat → Nat}
    (hF : Team (half m e) (Own s e) (Push m s) F)
    (away : Away (half m (1-e)) (G (1-e)) ∨ Away (half m e) F) : Fine m s (alter e F G) := by
  refine ⟨fun e' he' => ?_,fun e' he' t u ht hu => ?_⟩
  · by_cases c : e' = e
    · subst c; rw [alter_same]; exact hF
    · rw [alter_other c]; exact g.team e' he'
  · by_cases c : e' = e
    · subst c
      rw [alter_same,alter_other (by omega)]
      intro x y
      rcases away with a | a
      · exact a u hu y
      · exact a t ht x
    · have o : 1 - e' = e := by omega
      have o' : e' = 1 - e := by omega
      rw [alter_other c]
      rw [o] at hu ⊢
      rw [alter_same]
      intro x y
      rcases away with a | a
      · rw [o'] at ht x; exact a t ht x
      · exact a u hu y

def gap (n : Nat) (f : Nat → Nat) : Nat := total (fun t => (f t - 1) + (1 - f t)) (List.range n)

/-- One step of one hidden bar. -/
theorem team_move (pos : 0 < k) (le : m ≤ k) (he : e < 2) (g : Fine m s G) {t a : Nat}
    (ht : t < half m e) (near : a = G e t + 1 ∨ G e t = a + 1)
    (g' : Fine m s (alter e (put t a (G e)) G)) :
    Drift ((arms k m).play (lights k m)) (form s G) (form s (alter e (put t a (G e)) G)) := by
  have hb := (half_iff he).mp ht
  refine .step ⟨(form_legal pos le).mpr g,(form_legal pos le).mpr g',⟨.inr ⟨2*t+e,hb⟩,?_,?_⟩,
    by rw [form_read,form_read]⟩ (.stop _)
  · show alter e (put t a (G e)) G ((2*t+e)%2) ((2*t+e)/2) = G ((2*t+e)%2) ((2*t+e)/2) + 1 ∨
      G ((2*t+e)%2) ((2*t+e)/2) = alter e (put t a (G e)) G ((2*t+e)%2) ((2*t+e)/2) + 1
    rw [show (2*t+e)%2 = e by omega,show (2*t+e)/2 = t by omega,alter_same,put_same]
    exact near
  · intro j ne
    cases j with
    | inl v => rfl
    | inr c =>
      show alter e (put t a (G e)) G (c.val%2) (c.val/2) = G (c.val%2) (c.val/2)
      by_cases h : c.val%2 = e
      · rw [h,alter_same,put_other]
        intro h'
        apply ne
        have : c.val = 2*t+e := by omega
        rw [show c = ⟨2*t+e,hb⟩ from Fin.ext this]
      · rw [alter_other h]

/-- While nobody in the other team stands at E, a team can go to E completely. -/
theorem gather (pos : 0 < k) (le : m ≤ k) (he : e < 2) (N : Nat) :
    ∀ G, gap (half m e) (G e) ≤ N → Fine m s G → Away (half m (1-e)) (G (1-e)) →
      Drift ((arms k m).play (lights k m)) (form s G) (form s (alter e (fun _ => 1) G)) := by
  induction N with
  | zero =>
    intro G small _ away
    by_cases no : ∃ t, t < half m e ∧ G e t ≠ 1
    · exfalso
      obtain ⟨t,ht,ne⟩ := no
      have := total_lt (p := fun t => (G e t - 1) + (1 - G e t)) (q := fun _ => 0) (i := t)
        (fun _ => Nat.zero_le _) (by show 0 < (G e t - 1) + (1 - G e t); omega) _ (List.mem_range.mpr ht)
      unfold gap at small
      omega
    · rw [form_congr (G := G) (G' := alter e (fun _ => 1) G) ?_]
      · exact .stop _
      · intro e' _ t ht
        by_cases c : e' = e
        · subst c; rw [alter_same]
          exact Classical.byContradiction fun h => no ⟨t,ht,h⟩
        · rw [alter_other c]
  | succ N ih =>
    intro G small g away
    by_cases no : ∃ t, t < half m e ∧ G e t ≠ 1
    · obtain ⟨t,a,ht,near,team⟩ := team_step (g.team e he) no
      have g' := alter_fine he g team (Or.inl away)
      have closer : gap (half m e) (put t a (G e)) < gap (half m e) (G e) := by
        unfold gap
        refine total_lt (i := t) ?_ ?_ _ (List.mem_range.mpr ht)
        · intro u
          show (put t a (G e) u - 1) + (1 - put t a (G e) u) ≤ (G e u - 1) + (1 - G e u)
          by_cases c : u = t
          · subst c; rw [put_same]; omega
          · rw [put_other c]; exact Nat.le_refl _
        · show (put t a (G e) t - 1) + (1 - put t a (G e) t) < (G e t - 1) + (1 - G e t)
          rw [put_same]; omega
      have rest := ih (alter e (put t a (G e)) G) (by rw [alter_same]; omega) g'
        (by rw [alter_other (by omega)]; exact away)
      have same : alter e (fun _ => 1) (alter e (put t a (G e)) G) = alter e (fun _ => 1) G := by
        funext e'
        by_cases c : e' = e
        · subst c; rw [alter_same,alter_same]
        · rw [alter_other c,alter_other c,alter_other c]
      rw [same] at rest
      exact (team_move pos le he g ht (by omega) g').join rest
    · exact ih G (by
        have : gap (half m e) (G e) ≤ gap (half m e) (fun _ => 1) := by
          have : ∀ l : List Nat, (∀ t, t ∈ l → t < half m e) →
              total (fun t => (G e t - 1) + (1 - G e t)) l = 0 := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons t l ih =>
              intro h
              have one : G e t = 1 := Classical.byContradiction fun c =>
                no ⟨t,h t (List.mem_cons_self _ _),c⟩
              show (G e t - 1) + (1 - G e t) + total _ l = 0
              rw [ih fun t ht => h t (List.mem_cons_of_mem _ ht),one]
          unfold gap
          rw [this _ fun t ht => List.mem_range.mp ht]
          exact Nat.zero_le _
        have : gap (half m e) (fun _ => 1) = 0 := by
          unfold gap
          induction List.range (half m e) with
          | nil => rfl
          | cons _ l ih => show 0 + total _ l = 0; rw [ih]
        omega) g away

/-- While nobody in the other team stands at E, a team can be rearranged in any way. -/
theorem rearrange (pos : 0 < k) (le : m ≤ k) (he : e < 2) (g : Fine m s G)
    (away : Away (half m (1-e)) (G (1-e))) {F : Nat → Nat}
    (hF : Team (half m e) (Own s e) (Push m s) F) :
    Drift ((arms k m).play (lights k m)) (form s G) (form s (alter e F G)) := by
  have a := gather (s := s) pos le he _ G (Nat.le_refl _) g away
  have b := gather (s := s) pos le he _ (alter e F G) (Nat.le_refl _)
    (alter_fine he g hF (Or.inl away)) (by rw [alter_other (by omega)]; exact away)
  have same : alter e (fun _ => 1) (alter e F G) = alter e (fun _ => 1) G := by
    funext e'
    by_cases c : e' = e
    · subst c; rw [alter_same,alter_same]
    · rw [alter_other c,alter_other c,alter_other c]
  rw [same] at b
  exact a.join (drift_back b)

/-- Some bar of team `e` may stand at N or P. -/
def Free (m : Nat) (s : Fin k → Bool) (e : Nat) : Prop :=
  ∃ t, t < half m e ∧ (Own s e t ∨ Push m s t)

theorem shared (ge : k ≤ m + m/2) (he : e < 2) {t : Nat} (h : Push m s t) :
    t < half m e := by
  obtain ⟨lt,_⟩ := tail_on.mp h
  unfold half
  omega

theorem some_free (ge : k ≤ m + m/2) (h : Some s) : ∃ e, e < 2 ∧ Free m s e := by
  obtain ⟨v,hv⟩ := h
  have on : tail s v.val = true := (tail_fin s v).trans hv
  by_cases c : v.val < m
  · have h2 : v.val%2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨v.val%2,h2,v.val/2,(half_iff h2).mpr (by omega),Or.inl ?_⟩
    show tail s (2*(v.val/2) + v.val%2) = true
    rw [show 2*(v.val/2) + v.val%2 = v.val by omega]; exact on
  · have push : Push m s (v.val-m) := by
      show tail s (m + (v.val-m)) = true
      rw [show m + (v.val-m) = v.val by omega]; exact on
    exact ⟨0,by decide,v.val-m,shared ge (by decide) push,Or.inr push⟩

/-- A team whose switches are all off has somebody at E. -/
theorem tied (two : 2 ≤ m) (he : e < 2) (g : Fine m s G) (no : ¬Free m s e) :
    ∃ t, t < half m e ∧ G e t = 1 :=
  pressed (by unfold half; omega) (g.team e he) fun t ht =>
    ⟨fun h => no ⟨t,ht,Or.inl h⟩,fun h => no ⟨t,ht,Or.inr h⟩⟩

/-- Two poses are joined if only team `e` has a switch on and the other team is at E. -/
theorem joined_alone (pos : 0 < k) (le : m ≤ k) (two : 2 ≤ m) (he : e < 2) (none : ∀ t, ¬Push m s t)
    {F F' : Nat → Nat} (hF : Team (half m e) (Own s e) (Push m s) F)
    (hF' : Team (half m e) (Own s e) (Push m s) F') (a : Away (half m e) F)
    (a' : Away (half m e) F') :
    Drift ((arms k m).play (lights k m)) (form s (alter e F fun _ _ => 1))
      (form s (alter e F' fun _ _ => 1)) := by
  let n := half m e
  have hn : 0 < n := by show 0 < half m e; unfold half; omega
  let W : Fin n → Bool := fun t => tail s (2*t.val+e)
  -- the pose of the whole machine for a pose of the chain
  let put' : (Fin n → Nat) → Fin k ⊕ Fin m → Nat :=
    fun c => form s (alter e (fun t => nth c t + 2) fun _ _ => 1)
  have fine : ∀ c, (held (arrows n) (heads n) W).legal c →
      Fine m s (alter e (fun t => nth c t + 2) fun _ _ => 1) := by
    intro c ⟨lc,w⟩
    have base : ∀ e', Team (half m e') (Own s e') (Push m s) (fun _ => 1) := fun _ => team_ones
    have team : Team (half m e) (Own s e) (Push m s) (fun t => nth c t + 2) :=
      chain_team (arrows_legal.mp lc) fun t ht u => w ⟨t,ht⟩ ((heads_on ⟨t,ht⟩).mpr u)
    refine ⟨fun e' _ => ?_,fun e' he' t u _ _ => ?_⟩
    · by_cases h : e' = e
      · subst h; rw [alter_same]; exact team
      · rw [alter_other h]; exact base e'
    · intro x y
      by_cases h : e' = e
      · subst h
        rw [alter_same] at x
        exact absurd x (by show nth c t + 2 ≠ 1; omega)
      · rw [show 1 - e' = e by omega,alter_same] at y
        exact absurd y (by show nth c u + 2 ≠ 1; omega)
  have carry : ∀ c c', Drift (held (arrows n) (heads n) W) c c' →
      Drift ((arms k m).play (lights k m)) (put' c) (put' c') := by
    intro c c' h
    induction h with
    | stop => exact .stop _
    | @step c c1 _ q _ ih =>
      obtain ⟨lc,lc1,i,sl⟩ := q
      refine .step ⟨(form_legal pos le).mpr (fine _ lc),(form_legal pos le).mpr (fine _ lc1),
        ⟨.inr ⟨2*i.val+e,(half_iff he).mp i.isLt⟩,?_,?_⟩,by rw [form_read,form_read]⟩ ih
      · show alter e (fun t => nth c1 t + 2) (fun _ _ => 1) ((2*i.val+e)%2) ((2*i.val+e)/2) =
          alter e (fun t => nth c t + 2) (fun _ _ => 1) ((2*i.val+e)%2) ((2*i.val+e)/2) + 1 ∨
          alter e (fun t => nth c t + 2) (fun _ _ => 1) ((2*i.val+e)%2) ((2*i.val+e)/2) =
          alter e (fun t => nth c1 t + 2) (fun _ _ => 1) ((2*i.val+e)%2) ((2*i.val+e)/2) + 1
        rw [show (2*i.val+e)%2 = e by omega,show (2*i.val+e)/2 = i.val by omega,alter_same,
          alter_same]
        show nth c1 i.val + 2 = nth c i.val + 2 + 1 ∨ nth c i.val + 2 = nth c1 i.val + 2 + 1
        rw [nth_fin,nth_fin]
        have := sl.one
        omega
      · intro j ne
        cases j with
        | inl v => rfl
        | inr b =>
          show alter e (fun t => nth c1 t + 2) (fun _ _ => 1) (b.val%2) (b.val/2) =
            alter e (fun t => nth c t + 2) (fun _ _ => 1) (b.val%2) (b.val/2)
          by_cases h : b.val%2 = e
          · rw [h,alter_same,alter_same]
            have lt : b.val/2 < n := (half_iff he).mpr (by have := b.isLt; omega)
            have other : (⟨b.val/2,lt⟩ : Fin n) ≠ i := by
              intro x
              apply ne
              have x : b.val/2 = i.val := by rw [← x]
              rw [show b = ⟨2*i.val+e,(half_iff he).mp i.isLt⟩ from
                Fin.ext (by show b.val = 2*i.val+e; omega)]
            show nth c1 (b.val/2) + 2 = nth c (b.val/2) + 2
            have a := nth_fin c1 ⟨b.val/2,lt⟩
            have b' := nth_fin c ⟨b.val/2,lt⟩
            have a : nth c1 (b.val/2) = c1 ⟨b.val/2,lt⟩ := a
            have b' : nth c (b.val/2) = c ⟨b.val/2,lt⟩ := b'
            rw [a,b',sl.rest _ other]
          · rw [alter_other h,alter_other h]
  -- a team away from E comes from a pose of the chain
  have back : ∀ F, Team (half m e) (Own s e) (Push m s) F → Away (half m e) F →
      (held (arrows n) (heads n) W).legal (fun t : Fin n => F t.val - 2) ∧
      put' (fun t : Fin n => F t.val - 2) = form s (alter e F fun _ _ => 1) := by
    intro F hF a
    have high : ∀ t, t < n → 2 ≤ F t := by
      intro t ht
      have h1 := a t ht
      have h0 : F t ≠ 0 := fun h => none t (hF.push t ht h)
      omega
    obtain ⟨c,up⟩ := team_chain hF high
    have at' : ∀ {t}, t < n → nth (fun t : Fin n => F t.val - 2) t = F t - 2 :=
      fun h => nth_row (fun t => F t - 2) h
    have c' : Chain n (nth fun t : Fin n => F t.val - 2) := by
      refine ⟨fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
      · rw [at' ht]; exact c.size t ht
      · rw [at' (Nat.lt_of_succ_lt ht),at' ht]; exact c.near t ht
      · rw [at' (by omega),at' ht]; exact c.next t ht
    refine ⟨⟨arrows_legal.mpr c',fun v hv => ?_⟩,form_congr fun e' _ t ht => ?_⟩
    · have u := (heads_on v).mp hv
      unfold Up at u
      rw [at' v.isLt] at u
      exact up v.val v.isLt u
    · by_cases h : e' = e
      · subst h
        rw [alter_same,alter_same]
        show nth (fun t : Fin n => F t.val - 2) t + 2 = F t
        rw [at' ht]
        have := high t ht
        omega
      · rw [alter_other h,alter_other h]
  obtain ⟨l,e1⟩ := back F hF a
  obtain ⟨l',e2⟩ := back F' hF' a'
  rw [← e1,← e2]
  exact carry _ _ (held_joined (arrows_exact hn) (every n) mem_every l l')

/-- **The machine with two teams is exact.** It has k switches with two positions and m hidden
bars with at most six positions, for every k from m to m + m/2. -/
theorem arms_exact (two : 2 ≤ m) (le : m ≤ k) (ge : k ≤ m + m/2) :
    Realizes (arms k m) (lights k m) Some := by
  have pos : 0 < k := by omega
  have other : ∀ {e}, e < 2 → 1 - e < 2 := by omega
  have back : ∀ {e}, e < 2 → 1 - (1 - e) = e := by omega
  -- every setting except all off has a pose
  have full : ∀ s : Fin k → Bool, Some s → ∃ G, Fine m s G := by
    intro s hs
    obtain ⟨e,he,w,hw,free⟩ := some_free ge hs
    obtain ⟨F,hF,away⟩ := team_away (own := Own s e) (push := Push m s) hw free
    refine ⟨alter e F fun _ _ => 1,fun e' _ => ?_,fun e' he' t u ht hu x y => ?_⟩
    · by_cases h : e' = e
      · subst h; rw [alter_same]; exact hF
      · rw [alter_other h]; exact team_ones
    · by_cases h : e' = e
      · subst h; rw [alter_same] at x; exact away t ht x
      · rw [show 1 - e' = e by omega,alter_same] at y
        rw [show 1 - e' = e by omega] at hu
        exact away u hu y
  apply realizes
  · -- all off is impossible
    intro p lp
    obtain ⟨G,hG⟩ := form_self lp
    rw [hG] at lp
    have g := (form_legal pos le).mp lp
    apply Classical.byContradiction
    intro off
    have no : ∀ e, e < 2 → ¬Free m ((lights k m).read p) e := by
      intro e _ ⟨t,_,h⟩
      rcases h with h | h
      · obtain ⟨lt,on⟩ := tail_on.mp h; exact off ⟨_,on⟩
      · obtain ⟨lt,on⟩ := tail_on.mp h; exact off ⟨_,on⟩
    obtain ⟨t,ht,x⟩ := tied two (by decide) g (no 0 (by decide))
    obtain ⟨u,hu,y⟩ := tied two (by decide) g (no 1 (by decide))
    exact g.apart 0 (by decide) t u ht hu x y
  · intro s hs
    obtain ⟨G,g⟩ := full s hs
    exact ⟨_,(form_legal pos le).mpr g,form_read _ _⟩
  · -- every setting is connected
    intro p q lp lq same
    obtain ⟨G,hG⟩ := form_self lp
    obtain ⟨G',hG'⟩ := form_self lq
    rw [← same] at hG'
    generalize hs : (lights k m).read p = s at hG hG'
    rw [hG] at lp ⊢
    rw [hG'] at lq ⊢
    have g := (form_legal pos le).mp lp
    have g' := (form_legal pos le).mp lq
    have someone : ∀ G, Fine m s G → ∃ e, e < 2 ∧ Away (half m e) (G e) := by
      intro G g
      by_cases h : Away (half m 0) (G 0)
      · exact ⟨0,by decide,h⟩
      · refine ⟨1,by decide,fun u hu y => h fun t ht x => ?_⟩
        exact g.apart 0 (by decide) t u ht hu x y
    by_cases both : ∀ e, e < 2 → Free m s e
    · -- both teams can leave E
      have away : ∀ e, e < 2 → ∃ F, Team (half m e) (Own s e) (Push m s) F ∧ Away (half m e) F :=
        fun e he => by
          obtain ⟨t,ht,free⟩ := both e he
          exact team_away ht free
      obtain ⟨F0,t0,a0⟩ := away 0 (by decide)
      obtain ⟨F1,t1,a1⟩ := away 1 (by decide)
      let F : Nat → Nat → Nat := fun e => if e = 0 then F0 else F1
      have team : ∀ e, e < 2 → Team (half m e) (Own s e) (Push m s) (F e) ∧ Away (half m e) (F e) := by
        intro e he
        by_cases h : e = 0
        · subst h; exact ⟨t0,a0⟩
        · have h : e = 1 := by omega
          subst h; exact ⟨t1,a1⟩
      have reach : ∀ G, Fine m s G →
          Drift ((arms k m).play (lights k m)) (form s G) (form s F) := by
        intro G g
        obtain ⟨e,he,h⟩ := someone G g
        have a := rearrange pos le (other he) g (by rw [back he]; exact h) (team _ (other he)).1
        have g1 := alter_fine (other he) g (team _ (other he)).1 (Or.inl (by rw [back he]; exact h))
        have b := rearrange pos le he g1 (by rw [alter_same]; exact (team _ (other he)).2)
          (team _ he).1
        have final : (form s (alter e (F e) (alter (1-e) (F (1-e)) G)) : Fin k ⊕ Fin m → Nat) =
            form s F := by
          apply form_congr
          intro e' he' t _
          by_cases h : e' = e
          · subst h; rw [alter_same]
          · rw [alter_other h,show e' = 1-e by omega,alter_same]
        rw [final] at b
        exact a.join b
      exact (reach G g).join (drift_back (reach G' g'))
    · -- only one team can
      have hsome : Some s := by
        obtain ⟨v,hv⟩ : Some ((lights k m).read (form s G)) := by
          rw [form_read]
          apply Classical.byContradiction
          intro off
          have no : ∀ e, e < 2 → ¬Free m s e := by
            intro e _ ⟨t,_,h⟩
            rcases h with h | h
            · obtain ⟨_,on⟩ := tail_on.mp h; exact off ⟨_,on⟩
            · obtain ⟨_,on⟩ := tail_on.mp h; exact off ⟨_,on⟩
          obtain ⟨t,ht,x⟩ := tied two (by decide) g (no 0 (by decide))
          obtain ⟨u,hu,y⟩ := tied two (by decide) g (no 1 (by decide))
          exact g.apart 0 (by decide) t u ht hu x y
        rw [form_read] at hv
        exact ⟨v,hv⟩
      obtain ⟨e,he,free⟩ := some_free ge hsome
      have bound : ¬Free m s (1-e) := by
        intro h
        apply both
        intro e' he'
        by_cases c : e' = e
        · rw [c]; exact free
        · rw [show e' = 1-e by omega]; exact h
      have none : ∀ t, ¬Push m s t := fun t h => bound ⟨t,shared ge (other he) h,Or.inr h⟩
      have settle : ∀ G, Fine m s G → Away (half m e) (G e) ∧
          Drift ((arms k m).play (lights k m)) (form s G) (form s (alter e (G e) fun _ _ => 1)) := by
        intro G g
        obtain ⟨u,hu,y⟩ := tied two (other he) g bound
        have a : Away (half m e) (G e) := by
          intro t ht x
          exact g.apart e he t u ht hu x y
        refine ⟨a,?_⟩
        have d := rearrange pos le (other he) g (by rw [back he]; exact a) (F := fun _ => 1) team_ones
        rw [form_congr (G := alter (1-e) (fun _ => 1) G) (G' := alter e (G e) fun _ _ => 1)] at d
        · exact d
        · intro e' he' t _
          by_cases c : e' = e
          · subst c; rw [alter_same,alter_other (by omega)]
          · rw [alter_other c,show e' = 1-e by omega,alter_same]
      obtain ⟨a,d⟩ := settle G g
      obtain ⟨a',d'⟩ := settle G' g'
      exact (d.join (joined_alone pos le two he none (g.team e he) (g'.team e he) a a')).join
        (drift_back d')
  · -- a switch can be turned on in every pose
    apply exits_up
    intro s t v hs _ f low
    obtain ⟨G,g⟩ := full s hs
    have more : ∀ {n}, tail s n = true → tail t n = true := by
      intro n h
      obtain ⟨lt,on⟩ := tail_on.mp h
      refine tail_on.mpr ⟨lt,?_⟩
      rw [f.2 _ fun c => by rw [c,low] at on; cases on]
      exact on
    have g' : Fine m t G := by
      refine ⟨fun e he => ?_,g.apart⟩
      have a := g.team e he
      exact ⟨a.size,a.near,a.next,fun u hu h => more (a.own u hu h),fun u hu h => more (a.push u hu h)⟩
    have on : t v = true := by
      cases h : t v with
      | true => rfl
      | false => exact absurd (h.trans low.symm) f.1
    refine ⟨form s G,form t G,(form_legal pos le).mpr g,(form_legal pos le).mpr g',form_read _ _,
      form_read _ _,⟨Or.inl ?_,fun j ne => ?_⟩⟩
    · show (if t v = true then 1 else 0) = (if s v = true then 1 else 0) + 1
      rw [on,low]; rfl
    · cases j with
      | inr b => rfl
      | inl w =>
        show (if t w = true then 1 else 0) = if s w = true then 1 else 0
        rw [f.2 w fun c => ne (by rw [c]; rfl)]

/-- No bar of the machine has more than six positions. -/
theorem arms_short (i : Fin k ⊕ Fin m) : (arms k m).top i ≤ 5 := by
  cases i with
  | inl v => show 1 ≤ 5; decide
  | inr b => show peak m b.val ≤ 5; unfold peak; split <;> omega

/-- **The least number of hidden bars.** Take k switches with two positions each, k at least three.
The least number of hidden bars on straight tracks with which some machine is exact for "at least
one switch is on" is 2k/3, rounded up. -/
theorem least_hidden (three : 3 ≤ k) :
    Least (fun m => ∃ (M : Machine (Fin k ⊕ Fin m)) (on : Fin k → Nat → Bool),
      (∀ v, M.top (.inl v) ≤ 1) ∧ Realizes M (switches (Fin m) on) Some) ((2*k+2)/3) := by
  refine ⟨⟨arms k _,fun _ a => decide (a = 1),fun _ => Nat.le_refl 1,
    arms_exact (by omega) (by omega) (by omega)⟩,?_⟩
  intro m ⟨M,on,two,h⟩
  have := two_thirds three M on two h
  omega

end

end PairGates
