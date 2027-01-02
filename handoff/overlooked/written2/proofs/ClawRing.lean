-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
How often must one ring turn back to free several claws?

A ring turns past marks on a circle. Each mark sets some of the K claws to a
fixed position, whichever way the ring turns. All claws must be open at once.
Only changes of direction are counted.

* `few_turns`. If a start with every claw closed can be won, then every start
  can be won with at most K-2 changes of direction, for every K from 2 on.
  A claw may have any number of opening and closing teeth here. So more teeth
  do not make a deeper ring. Only more claws do.
* `two_teeth`. The same for one opening and one closing tooth on each claw.
* `sharp`. For every K from 2 on the nested ring can be closed and opened from
  everywhere, and with all claws closed it needs K-2 changes of direction.

Read a winning play backwards from its last stop. The marks passed so far form
an interval that grows to the right or to the left, and a claw is decided by
the first of its marks that is met. Each new run of growth must meet a new
claw, and the first two claws can always share a run.

Not covered: the distance turned, the test for one stopping place, and real
pegs that change lanes. See research/travel/claw_ring.md.
-/
set_option autoImplicit false
namespace ClawRing

/-! ## The ring

Stops are integers and mark x lies between the stops x and x+1. `hit j x` is
`some true` if mark x opens claw j, `some false` if it closes it and `none` if
it does not touch it. On a ring with n marks `hit j` repeats after n. -/

abbrev Marks := Nat → Int → Option Bool
abbrev Place := Int × (Nat → Bool)

/-- One click to the right (`true`) or to the left (`false`). -/
def click (hit : Marks) (d : Bool) (c : Place) : Place :=
  if d then (c.1+1, fun j => (hit j c.1).getD (c.2 j))
  else (c.1-1, fun j => (hit j (c.1-1)).getD (c.2 j))

def play (hit : Marks) : List Bool → Place → Place
  | [], c => c
  | d::w, c => play hit w (click hit d c)

/-- The number of changes of direction. -/
def turns : List Bool → Nat
  | a::b::w => (if a = b then 0 else 1) + turns (b::w)
  | [] => 0
  | [_] => 0

/-- All of the first K claws are open. -/
def Open (K : Nat) (c : Place) : Prop := ∀ j, j < K → c.2 j = true
def Closed (K : Nat) (c : Place) : Prop := ∀ j, j < K → c.2 j = false

theorem play_append (hit : Marks) (u v : List Bool) (c : Place) :
    play hit (u++v) c = play hit v (play hit u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-! ## Reading a play backwards -/

/-- Some mark from l to r-1 touches claw j. -/
def Met (hit : Marks) (l r : Int) (j : Nat) : Prop :=
  ∃ x, l ≤ x ∧ x < r ∧ hit j x ≠ none

/-- The marks from l to r-1 can be met from one stop in k runs, the last one in
direction d, so that the first K claws each meet an opening mark first. -/
inductive Grow (hit : Marks) (K : Nat) (p : Int) : Bool → Nat → Int → Int → Prop
  | start (d : Bool) : Grow hit K p d 1 p p
  | right {k l r} : Grow hit K p true k l r →
      (∀ j, j < K → ¬Met hit l r j → hit j r ≠ some false) → Grow hit K p true k l (r+1)
  | left {k l r} : Grow hit K p false k l r →
      (∀ j, j < K → ¬Met hit l r j → hit j (l-1) ≠ some false) → Grow hit K p false k (l-1) r
  | turn {d k l r} : Grow hit K p d k l r → Grow hit K p (!d) (k+1) l r

theorem Grow.bounds {hit K p d k l r} (h : Grow hit K p d k l r) : l ≤ p ∧ p ≤ r ∧ 1 ≤ k := by
  induction h <;> omega

theorem Met.mono {hit l r l' r' j} (h : Met hit l r j) (hl : l' ≤ l) (hr : r ≤ r') :
    Met hit l' r' j := by
  obtain ⟨x,a,b,c⟩ := h
  exact ⟨x,by omega,by omega,c⟩

theorem met_right {hit l r j} (h : Met hit l (r+1) j) : Met hit l r j ∨ hit j r ≠ none := by
  obtain ⟨x,a,b,c⟩ := h
  by_cases e : x = r
  · exact Or.inr (e ▸ c)
  exact Or.inl ⟨x,a,by omega,c⟩

theorem met_left {hit l r j} (h : Met hit (l-1) r j) : Met hit l r j ∨ hit j (l-1) ≠ none := by
  obtain ⟨x,a,b,c⟩ := h
  by_cases e : x = l-1
  · exact Or.inr (e ▸ c)
  exact Or.inl ⟨x,by omega,b,c⟩

theorem getD_true {v : Option Bool} {b : Bool} (h : v ≠ some false) (hb : v = none → b = true) :
    v.getD b = true := by
  cases v with
  | none => exact hb rfl
  | some a => cases a <;> simp_all

theorem not_false_of {v : Option Bool} {b : Bool} (h : v.getD b = true) : v ≠ some false := by
  intro e
  simp [e] at h

theorem turns_same (d : Bool) (w : List Bool) : turns (d::d::w) = turns (d::w) := by
  simp [turns]

theorem turns_le (d e : Bool) (w : List Bool) : turns (d::w) ≤ turns (e::w) + 1 := by
  cases w with
  | nil => simp [turns]
  | cons a w => simp only [turns]; split <;> split <;> omega

theorem turns_tail (d : Bool) (w : List Bool) : turns w ≤ turns (d::w) := by
  cases w with
  | nil => simp [turns]
  | cons a w => simp only [turns]; omega

theorem one_more (d a e : Bool) (k n : Nat) (h : k + (if e = a then 1 else 0) ≤ n+1) :
    (e = !d → k ≤ (if d = a then 0 else 1) + n + 1) ∧
    (e = d → k ≤ (if d = a then 0 else 1) + n) := by
  cases d <;> cases a <;> cases e <;> simp at h ⊢ <;> omega

/-- A play that ends with every claw open grows an interval with one run for
each leg, and every claw it does not meet was open from the start. -/
theorem backward (hit : Marks) (K : Nat) (w : List Bool) : ∀ (d : Bool) (x : Int) (s : Nat → Bool),
    Open K (play hit (d::w) (x,s)) → ∃ p e k l r, Grow hit K p e k l r ∧ l ≤ x ∧ x ≤ r ∧
      k + (if e = d then 1 else 0) ≤ turns (d::w) + 1 ∧
      ∀ j, j < K → ¬Met hit l r j → s j = true := by
  have core : ∀ (d : Bool) (x : Int) (s : Nat → Bool) (p : Int) (e : Bool) (k : Nat) (l r : Int)
      (t : Nat), Grow hit K p e k l r → l ≤ (click hit d (x,s)).1 → (click hit d (x,s)).1 ≤ r →
      (e = !d → k ≤ t+1) → (e = d → k ≤ t) →
      (∀ j, j < K → ¬Met hit l r j → (click hit d (x,s)).2 j = true) →
      ∃ p e k l r, Grow hit K p e k l r ∧ l ≤ x ∧ x ≤ r ∧
        k + (if e = d then 1 else 0) ≤ t + 1 ∧
        ∀ j, j < K → ¬Met hit l r j → s j = true := by
    intro d x s p e k l r t g hl hr same other done
    have bill : k + (if e = d then 1 else 0) ≤ t + 1 := by
      by_cases h : e = d
      · have := other h; simp [h]; omega
      · have : e = !d := by cases e <;> cases d <;> simp_all
        have := same this; simp [h]; omega
    have ahead : Grow hit K p (!d) k l r ∨ Grow hit K p (!d) (k+1) l r ∧ k ≤ t := by
      by_cases h : e = d
      · exact Or.inr ⟨h ▸ g.turn,other h⟩
      · have : e = !d := by cases e <;> cases d <;> simp_all
        exact Or.inl (this ▸ g)
    have dir : ∃ k', Grow hit K p (!d) k' l r ∧ k' ≤ t+1 := by
      rcases ahead with a|a
      · by_cases h : e = d
        · exact ⟨k,a,by have := other h; omega⟩
        · exact ⟨k,a,same (by cases e <;> cases d <;> simp_all)⟩
      · exact ⟨k+1,a.1,by omega⟩
    cases d with
    | true =>
      simp only [click, if_true] at hl hr done
      by_cases inside : l ≤ x
      · refine ⟨p,e,k,l,r,g,inside,by omega,bill,fun j hj no => ?_⟩
        have := done j hj no
        have none : hit j x = none := by
          false_or_by_contra
          rename_i h
          exact no ⟨x,inside,by omega,h⟩
        simpa [none] using this
      have at' : x = l-1 := by omega
      subst at'
      obtain ⟨k',g',hk⟩ := dir
      refine ⟨p,false,k',l-1,r,g'.left fun j hj no => not_false_of (done j hj no),
        by omega,by omega,by simpa using hk,fun j hj no => ?_⟩
      have none : hit j (l-1) = none := by
        false_or_by_contra
        rename_i h
        exact no ⟨l-1,by omega,by have := g.bounds; omega,h⟩
      have := done j hj fun m => no (m.mono (by omega) (by omega))
      simpa [none] using this
    | false =>
      simp only [click, Bool.false_eq_true, if_false] at hl hr done
      by_cases inside : x ≤ r
      · refine ⟨p,e,k,l,r,g,by omega,inside,bill,fun j hj no => ?_⟩
        have := done j hj no
        have none : hit j (x-1) = none := by
          false_or_by_contra
          rename_i h
          exact no ⟨x-1,hl,by omega,h⟩
        simpa [none] using this
      have at' : x-1 = r := by omega
      rw [at'] at done
      obtain ⟨k',g',hk⟩ := dir
      refine ⟨p,true,k',l,r+1,g'.right fun j hj no => not_false_of (done j hj no),
        by omega,by omega,by simpa using hk,fun j hj no => ?_⟩
      have none : hit j r = none := by
        false_or_by_contra
        rename_i h
        exact no ⟨r,by have := g.bounds; omega,by omega,h⟩
      have := done j hj fun m => no (m.mono (by omega) (by omega))
      simpa [none] using this
  induction w with
  | nil =>
    intro d x s win
    exact core d x s _ (!d) 1 _ _ 0 (.start _) (Int.le_refl _) (Int.le_refl _) (by omega)
      (by cases d <;> simp) fun j hj _ => win j hj
  | cons a w ih =>
    intro d x s win
    obtain ⟨p,e,k,l,r,g,hl,hr,hk,done⟩ := ih a (click hit d (x,s)).1 (click hit d (x,s)).2 win
    have := one_more d a e k _ hk
    exact core d x s p e k l r (turns (d::a::w)) g hl hr this.1 this.2 done

/-! ## Playing a plan -/

/-- The stop where a plan begins, seen forwards in time. -/
def far (d : Bool) (l r : Int) : Int := if d then r else l

/-- Going straight through marks that were all met changes only met claws. -/
theorem sweep_right (hit : Marks) (m : Nat) (l : Int) (s : Nat → Bool) :
    (play hit (List.replicate m true) (l,s)).1 = l+m ∧
    ∀ j, ¬Met hit l (l+m) j → (play hit (List.replicate m true) (l,s)).2 j = s j := by
  induction m generalizing l s with
  | zero => exact ⟨by simp [play],fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (l+1) (fun j => (hit j l).getD (s j))
    refine ⟨?_,fun j no => ?_⟩
    · show (play hit (List.replicate m true) (l+1,_)).1 = _
      rw [a]; omega
    · show (play hit (List.replicate m true) (l+1,_)).2 j = _
      rw [b j fun h => no (h.mono (by omega) (by omega))]
      have : hit j l = none := by
        false_or_by_contra
        rename_i h
        exact no ⟨l,by omega,by omega,h⟩
      simp [this]

theorem sweep_left (hit : Marks) (m : Nat) (r : Int) (s : Nat → Bool) :
    (play hit (List.replicate m false) (r,s)).1 = r-m ∧
    ∀ j, ¬Met hit (r-m) r j → (play hit (List.replicate m false) (r,s)).2 j = s j := by
  induction m generalizing r s with
  | zero => exact ⟨by simp [play],fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (r-1) (fun j => (hit j (r-1)).getD (s j))
    refine ⟨?_,fun j no => ?_⟩
    · show (play hit (List.replicate m false) (r-1,_)).1 = _
      rw [a]; omega
    · show (play hit (List.replicate m false) (r-1,_)).2 j = _
      rw [b j fun h => no (h.mono (by omega) (by omega))]
      have : hit j (r-1) = none := by
        false_or_by_contra
        rename_i h
        exact no ⟨r-1,by omega,by omega,h⟩
      simp [this]

theorem turns_replicate (d : Bool) (m : Nat) (w : List Bool) :
    turns (d::(List.replicate m d ++ w)) = turns (d::w) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,turns_same,ih]

/-- A plan with k runs is a play with at most k-1 changes of direction that
opens every claw it meets, whatever was open before. -/
theorem forward {hit : Marks} {K : Nat} {p d k l r} (g : Grow hit K p d k l r) :
    ∃ w, turns ((!d)::w) + 1 ≤ k ∧ ∀ s j, j < K →
      (play hit w (far d l r,s)).2 j = true ∨
        ¬Met hit l r j ∧ (play hit w (far d l r,s)).2 j = s j := by
  induction g with
  | start d =>
    refine ⟨[],by simp [turns],fun s j _ => Or.inr ⟨?_,rfl⟩⟩
    rintro ⟨x,a,b,_⟩
    omega
  | @right k l r _ ok ih =>
    obtain ⟨w,t,f⟩ := ih
    refine ⟨false::w,by rw [Bool.not_true,turns_same]; exact t,fun s j hj => ?_⟩
    have e : click hit false (far true l (r+1),s) = (far true l r,fun j => (hit j r).getD (s j)) := by
      simp [click,far,Int.add_sub_cancel]
    simp only [play,e]
    rcases f (fun j => (hit j r).getD (s j)) j hj with h|⟨no,h⟩
    · exact Or.inl h
    rw [h]
    cases v : hit j r with
    | none =>
      exact Or.inr ⟨fun m => (met_right m).elim no (· v),rfl⟩
    | some b =>
      cases b with
      | true => exact Or.inl rfl
      | false => exact absurd v (ok j hj no)
  | @left k l r _ ok ih =>
    obtain ⟨w,t,f⟩ := ih
    refine ⟨true::w,by rw [Bool.not_false,turns_same]; exact t,fun s j hj => ?_⟩
    have e : click hit true (far false (l-1) r,s) =
        (far false l r,fun j => (hit j (l-1)).getD (s j)) := by
      simp [click,far,Int.sub_add_cancel]
    simp only [play,e]
    rcases f (fun j => (hit j (l-1)).getD (s j)) j hj with h|⟨no,h⟩
    · exact Or.inl h
    rw [h]
    cases v : hit j (l-1) with
    | none =>
      exact Or.inr ⟨fun m => (met_left m).elim no (· v),rfl⟩
    | some b =>
      cases b with
      | true => exact Or.inl rfl
      | false => exact absurd v (ok j hj no)
  | @turn d k l r g ih =>
    obtain ⟨w,t,f⟩ := ih
    have b := g.bounds
    obtain ⟨m,hm⟩ : ∃ m : Nat, r = l+m := by
      obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r-l by omega)
      exact ⟨m,by omega⟩
    refine ⟨List.replicate m d ++ w,?_,fun s j hj => ?_⟩
    · rw [Bool.not_not,turns_replicate]
      have := turns_le d (!d) w
      omega
    have pass : (play hit (List.replicate m d) (far (!d) l r,s)).1 = far d l r ∧
        (¬Met hit l r j → (play hit (List.replicate m d) (far (!d) l r,s)).2 j = s j) := by
      cases d with
      | true =>
        have := sweep_right hit m l s
        simp only [far,Bool.not_true,Bool.false_eq_true,if_false,if_true,hm]
        exact ⟨this.1,this.2 j⟩
      | false =>
        have := sweep_left hit m r s
        have back : r-m = l := by omega
        rw [back] at this
        simp only [far,Bool.not_false,Bool.false_eq_true,if_false,if_true]
        exact ⟨this.1,this.2 j⟩
    rw [play_append]
    have shape : play hit (List.replicate m d) (far (!d) l r,s) =
        (far d l r,(play hit (List.replicate m d) (far (!d) l r,s)).2) := Prod.ext pass.1 rfl
    rw [shape]
    rcases f _ j hj with h|⟨no,h⟩
    · exact Or.inl h
    exact Or.inr ⟨no,h.trans (pass.2 no)⟩

/-! ## Counting the claws that were met -/

open Classical in
/-- How many of the first K numbers satisfy P. -/
noncomputable def tally (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | K+1 => tally P K + (if P K then 1 else 0)

theorem tally_le (P : Nat → Prop) (K : Nat) : tally P K ≤ K := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih => simp only [tally]; split <;> omega

theorem tally_mono {P Q : Nat → Prop} {K : Nat} (h : ∀ j, j < K → P j → Q j) :
    tally P K ≤ tally Q K := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    have := ih fun j hj => h j (by omega)
    have top := h K (by omega)
    simp only [tally]
    split <;> split <;> first | omega | (rename_i a b; exact absurd (top a) b)

theorem tally_lt {P Q : Nat → Prop} {K a : Nat} (h : ∀ j, j < K → P j → Q j) (ha : a < K)
    (no : ¬P a) (yes : Q a) : tally P K + 1 ≤ tally Q K := by
  induction K with
  | zero => omega
  | succ K ih =>
    have top := h K (by omega)
    simp only [tally]
    by_cases e : a = K
    · subst e
      have := tally_mono (K:=a) fun j hj => h j (by omega)
      simp [no,yes]
      omega
    have := ih (fun j hj => h j (by omega)) (by omega)
    split <;> split <;> first | omega | (rename_i a b; exact absurd (top a) b)

/-! ## At most K-2 changes of direction -/

theorem Grow.extend_right {hit : Marks} {K : Nat} {p k l r} (m : Nat)
    (g : Grow hit K p true k l r)
    (free : ∀ x, r ≤ x → x < r+m → ∀ j, j < K → hit j x ≠ none → Met hit l r j) :
    Grow hit K p true k l (r+m) := by
  induction m with
  | zero => simpa using g
  | succ m ih =>
    have := (ih fun x a b => free x a (by omega)).right fun j hj no bad =>
      no ((free (r+m) (by omega) (by omega) j hj (by simp [bad])).mono (by omega) (by omega))
    have e : r + ((m+1 : Nat) : Int) = r+m+1 := by omega
    rw [e]
    exact this

theorem Grow.extend_left {hit : Marks} {K : Nat} {p k l r} (m : Nat)
    (g : Grow hit K p false k l r)
    (free : ∀ x, l-m ≤ x → x < l → ∀ j, j < K → hit j x ≠ none → Met hit l r j) :
    Grow hit K p false k (l-m) r := by
  induction m with
  | zero => simpa using g
  | succ m ih =>
    have := (ih fun x a b => free x (by omega) b).left fun j hj no bad =>
      no ((free (l-m-1) (by omega) (by omega) j hj (by simp [bad])).mono (by omega) (by omega))
    have e : l - ((m+1 : Nat) : Int) = l-m-1 := by omega
    rw [e]
    exact this

/-- A thrifty plan over the marks from l to r-1. It is ready to grow either way
with at most one run for each claw met, and once two claws are met one of the
two ways saves a run. -/
def Thrifty (hit : Marks) (K : Nat) (l r : Int) : Prop :=
  (∀ e, ∃ p k, Grow hit K p e k l r ∧ k ≤ tally (Met hit l r) K) ∧
  (tally (Met hit l r) K ≤ 1 ∨ ∃ p e k, Grow hit K p e k l r ∧ k+1 ≤ tally (Met hit l r) K)

theorem thrifty_of {hit : Marks} {K : Nat} {p e k l r} (g : Grow hit K p e k l r)
    (h : k+1 ≤ tally (Met hit l r) K) : Thrifty hit K l r := by
  refine ⟨fun d => ?_,Or.inr ⟨p,e,k,g,h⟩⟩
  by_cases s : d = e
  · exact ⟨p,k,s ▸ g,by omega⟩
  have : d = !e := by cases d <;> cases e <;> simp_all
  exact ⟨p,k+1,this ▸ g.turn,h⟩

/-- The first claw can be met in either direction, by moving the last stop. -/
theorem thrifty_first {hit : Marks} {K a : Nat} {x : Int} (ha : a < K) (h : hit a x ≠ none)
    (ok : ∀ j, j < K → hit j x ≠ some false) : Thrifty hit K x (x+1) := by
  have met : Met hit x (x+1) a := ⟨x,by omega,by omega,h⟩
  have one : 1 ≤ tally (Met hit x (x+1)) K := by
    have := tally_lt (P:=fun _ => False) (Q:=Met hit x (x+1)) (fun _ _ => False.elim) ha id met
    omega
  have R : Grow hit K x true 1 x (x+1) := (Grow.start true).right fun j hj _ => ok j hj
  have L : Grow hit K (x+1) false 1 x (x+1) := by
    have := (Grow.start (hit:=hit) (K:=K) (p:=x+1) false).left fun j hj _ => by
      rw [Int.add_sub_cancel]; exact ok j hj
    rwa [Int.add_sub_cancel] at this
  refine ⟨fun e => ?_,?_⟩
  · cases e with
    | true => exact ⟨x,1,R,one⟩
    | false => exact ⟨x+1,1,L,one⟩
  by_cases two : tally (Met hit x (x+1)) K ≤ 1
  · exact Or.inl two
  exact Or.inr ⟨x,true,1,R,by omega⟩

/-- Every plan can be replaced by a thrifty one that meets the same claws. -/
theorem thrifty {hit : Marks} {K : Nat} {p d k l r} (g : Grow hit K p d k l r) :
    (∀ j, j < K → ¬Met hit l r j) ∨ ∃ l' r', l ≤ r' ∧ l' ≤ r ∧
      (∀ j, j < K → Met hit l r j → Met hit l' r' j) ∧ Thrifty hit K l' r' := by
  induction g with
  | start =>
    refine Or.inl ?_
    rintro j _ ⟨x,a,b,_⟩
    omega
  | turn _ ih => exact ih
  | @right k l r g ok ih =>
    rcases ih with none|⟨l',r',hl,hr,same,best⟩
    · by_cases new : ∃ a, a < K ∧ hit a r ≠ Option.none
      · obtain ⟨a,ha,h⟩ := new
        have := g.bounds
        refine Or.inr ⟨r,r+1,by omega,by omega,fun j hj m => ?_,
          thrifty_first ha h fun j hj => ok j hj (none j hj)⟩
        exact ⟨r,by omega,by omega,(met_right m).resolve_left (none j hj)⟩
      · refine Or.inl fun j hj m => ?_
        exact (met_right m).elim (none j hj) fun h => new ⟨j,hj,h⟩
    by_cases new : ∃ a, a < K ∧ hit a r ≠ Option.none ∧ ¬Met hit l' r' a
    · obtain ⟨a,ha,h,no⟩ := new
      have out : r' ≤ r := by
        false_or_by_contra
        exact no ⟨r,hr,by omega,h⟩
      obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r-r' by omega)
      have hm : r = r'+m := by omega
      subst hm
      obtain ⟨p',k',g',hk⟩ := best.1 true
      have g2 := (g'.extend_right m fun x a b j hj h => same j hj ⟨x,by omega,b,h⟩).right
        fun j hj no => ok j hj fun q => no ((same j hj q).mono (by omega) (by omega))
      refine Or.inr ⟨l',r'+m+1,by omega,by omega,fun j hj q => ?_,thrifty_of g2 ?_⟩
      · rcases met_right q with q|q
        · exact (same j hj q).mono (by omega) (by omega)
        · exact ⟨_,hr,by omega,q⟩
      have := tally_lt (P:=Met hit l' r') (Q:=Met hit l' (r'+m+1)) (K:=K) (a:=a)
        (fun j _ q => q.mono (by omega) (by omega)) ha no ⟨_,hr,by omega,h⟩
      omega
    · refine Or.inr ⟨l',r',hl,by omega,fun j hj q => ?_,best⟩
      rcases met_right q with q|q
      · exact same j hj q
      · false_or_by_contra
        rename_i no
        exact new ⟨j,hj,q,no⟩
  | @left k l r g ok ih =>
    rcases ih with none|⟨l',r',hl,hr,same,best⟩
    · by_cases new : ∃ a, a < K ∧ hit a (l-1) ≠ Option.none
      · obtain ⟨a,ha,h⟩ := new
        have := g.bounds
        refine Or.inr ⟨l-1,l-1+1,by omega,by omega,fun j hj m => ?_,
          thrifty_first ha h fun j hj => ok j hj (none j hj)⟩
        exact ⟨l-1,by omega,by omega,(met_left m).resolve_left (none j hj)⟩
      · refine Or.inl fun j hj m => ?_
        exact (met_left m).elim (none j hj) fun h => new ⟨j,hj,h⟩
    by_cases new : ∃ a, a < K ∧ hit a (l-1) ≠ Option.none ∧ ¬Met hit l' r' a
    · obtain ⟨a,ha,h,no⟩ := new
      have out : l ≤ l' := by
        false_or_by_contra
        exact no ⟨l-1,by omega,by omega,h⟩
      obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l'-l by omega)
      have hm : l = l'-m := by omega
      subst hm
      obtain ⟨p',k',g',hk⟩ := best.1 false
      have g2 := (g'.extend_left m fun x a b j hj h => same j hj ⟨x,a,by omega,h⟩).left
        fun j hj no => ok j hj fun q => no ((same j hj q).mono (by omega) (by omega))
      refine Or.inr ⟨l'-m-1,r',by omega,by omega,fun j hj q => ?_,thrifty_of g2 ?_⟩
      · rcases met_left q with q|q
        · exact (same j hj q).mono (by omega) (by omega)
        · exact ⟨_,by omega,by omega,q⟩
      have := tally_lt (P:=Met hit l' r') (Q:=Met hit (l'-m-1) r') (K:=K) (a:=a)
        (fun j _ q => q.mono (by omega) (by omega)) ha no ⟨_,by omega,by omega,h⟩
      omega
    · refine Or.inr ⟨l',r',by omega,hr,fun j hj q => ?_,best⟩
      rcases met_left q with q|q
      · exact same j hj q
      · false_or_by_contra
        rename_i no
        exact new ⟨j,hj,q,no⟩

theorem tally_all {P : Nat → Prop} {K : Nat} (h : ∀ j, j < K → P j) : tally P K = K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [tally,h K (by omega),ih fun j hj => h j (by omega)]

/-- A plan that meets all of K claws can be had with at most K-1 runs. -/
theorem short_plan {hit : Marks} {K : Nat} {p d k l r} (two : 2 ≤ K) (g : Grow hit K p d k l r)
    (all : ∀ j, j < K → Met hit l r j) : ∃ p d k l r, Grow hit K p d k l r ∧ k+1 ≤ K ∧
      ∀ j, j < K → Met hit l r j := by
  rcases thrifty g with none|⟨l',r',_,_,same,_,best⟩
  · exact absurd (all 0 (by omega)) (none 0 (by omega))
  have full := tally_all fun j hj => same j hj (all j hj)
  rcases best with h|⟨p',e,k',g',hk⟩
  · omega
  exact ⟨p',e,k',l',r',g',by omega,fun j hj => same j hj (all j hj)⟩

/-! ## Any start -/

/-- After n marks the ring repeats. -/
def Ring (n : Nat) (hit : Marks) : Prop := 0 < n ∧ ∀ j x, hit j (x+n) = hit j x

theorem Ring.shift {n hit} (h : Ring n hit) (j : Nat) (x : Int) (m : Nat) :
    hit j (x+n*m) = hit j x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x + (n:Int)*((m+1:Nat):Int) = x+n*m+n := by
      rw [Int.natCast_add,Int.mul_add]; omega
    rw [e,h.2,ih]

/-- Moving the start by whole turns changes nothing. -/
theorem play_shift {n hit} (h : Ring n hit) (m : Nat) (w : List Bool) (x : Int) (s : Nat → Bool) :
    (play hit w (x+n*m,s)).2 = (play hit w (x,s)).2 := by
  induction w generalizing x s with
  | nil => rfl
  | cons d w ih =>
    cases d with
    | true =>
      show (play hit w (x+n*m+1,fun j => (hit j (x+n*m)).getD (s j))).2 = _
      have e : (fun j => (hit j (x+n*m)).getD (s j)) = fun j => (hit j x).getD (s j) := by
        funext j; rw [h.shift]
      have e2 : x+n*m+1 = x+1+n*m := by omega
      rw [e,e2,ih]
      rfl
    | false =>
      show (play hit w (x+n*m-1,fun j => (hit j (x+n*m-1)).getD (s j))).2 = _
      have e2 : x+n*m-1 = x-1+n*m := by omega
      have e : (fun j => (hit j (x-1+n*m)).getD (s j)) = fun j => (hit j (x-1)).getD (s j) := by
        funext j; rw [h.shift]
      rw [e2,e,ih]
      rfl

/-- A plan that meets every claw wins from every start, with fewer changes of
direction than runs. -/
theorem from_anywhere {n hit K p d k l r} (ring : Ring n hit) (g : Grow hit K p d k l r)
    (all : ∀ j, j < K → Met hit l r j) (y : Int) (s : Nat → Bool) :
    ∃ w, turns w + 1 ≤ k ∧ Open K (play hit w (y,s)) := by
  obtain ⟨w,t,f⟩ := forward g
  have win : ∀ s, Open K (play hit w (far d l r,s)) := fun s j hj =>
    (f s j hj).resolve_right fun h => h.1 (all j hj)
  have pos := ring.1
  have big : ∀ z : Int, z ≤ n*z.natAbs := by
    intro z
    have : (z.natAbs:Int) ≤ n*z.natAbs := by
      have := Nat.mul_le_mul_right z.natAbs (show 1 ≤ n by omega)
      have h := Int.ofNat_le.mpr this
      rw [Nat.one_mul,Int.ofNat_mul] at h
      exact h
    omega
  cases d with
  | true =>
    simp only [far,if_true] at win
    have := big (r-y)
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y+n*(r-y).natAbs-r by omega)
    refine ⟨List.replicate m false ++ w,?_,?_⟩
    · have := turns_replicate false m w
      have := turns_tail false (List.replicate m false ++ w)
      simp only [Bool.not_true] at t
      omega
    intro j hj
    rw [← play_shift ring (r-y).natAbs,play_append]
    have at' : (play hit (List.replicate m false) (y+n*(r-y).natAbs,s)).1 = r := by
      rw [(sweep_left hit m _ s).1]; omega
    rw [show play hit (List.replicate m false) (y+n*(r-y).natAbs,s) = (r,_) from Prod.ext at' rfl]
    exact win _ j hj
  | false =>
    simp only [far,Bool.false_eq_true,if_false] at win
    have := big (y-l)
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l+n*(y-l).natAbs-y by omega)
    refine ⟨List.replicate m true ++ w,?_,?_⟩
    · have := turns_replicate true m w
      have := turns_tail true (List.replicate m true ++ w)
      simp only [Bool.not_false] at t
      omega
    intro j hj
    rw [play_append]
    have at' : (play hit (List.replicate m true) (y,s)).1 = l+n*(y-l).natAbs := by
      rw [(sweep_right hit m _ s).1]; omega
    rw [show play hit (List.replicate m true) (y,s) = (l+n*(y-l).natAbs,_) from Prod.ext at' rfl,
      play_shift ring]
    exact win _ j hj

/-- A winning play from closed claws gives a plan that meets every claw. -/
theorem plan_of_win {hit : Marks} {K : Nat} (pos : 0 < K) {w : List Bool} {x : Int}
    {s : Nat → Bool} (closed : Closed K (x,s)) (win : Open K (play hit w (x,s))) :
    ∃ p e k l r, Grow hit K p e k l r ∧ k ≤ turns w + 1 ∧ ∀ j, j < K → Met hit l r j := by
  cases w with
  | nil => exact absurd (win 0 pos) (by simp [play,closed 0 pos])
  | cons d w =>
    obtain ⟨p,e,k,l,r,g,_,_,hk,done⟩ := backward hit K w d x s win
    refine ⟨p,e,k,l,r,g,by omega,fun j hj => ?_⟩
    false_or_by_contra
    rename_i no
    have shut : s j = false := closed j hj
    have := done j hj no
    rw [shut] at this
    exact absurd this (by decide)

/-- **At most K-2 changes of direction.** If a ring of K claws can be won from
one start with all claws closed, then it can be won from every start, with at
most K-2 changes of direction. -/
theorem few_turns {n K : Nat} {hit : Marks} (ring : Ring n hit) (two : 2 ≤ K) {w : List Bool}
    {c : Place} (closed : Closed K c) (win : Open K (play hit w c)) (start : Place) :
    ∃ w', turns w' ≤ K-2 ∧ Open K (play hit w' start) := by
  obtain ⟨p,e,k,l,r,g,_,all⟩ := plan_of_win (by omega) (x:=c.1) (s:=c.2) closed win
  obtain ⟨p,e,k,l,r,g,hk,all⟩ := short_plan two g all
  obtain ⟨w',t,h⟩ := from_anywhere ring g all start.1 start.2
  exact ⟨w',by omega,h⟩

/-! ## One opening and one closing tooth -/

/-- Claw j opens at mark `a j` and closes at mark `b j` of a ring with n marks. -/
def teeth (n : Nat) (a b : Nat → Nat) : Marks := fun j x =>
  if x % n = a j then some true else if x % n = b j then some false else none

theorem teeth_ring {n : Nat} (pos : 0 < n) (a b : Nat → Nat) : Ring n (teeth n a b) :=
  ⟨pos,fun j x => by simp only [teeth,Int.add_emod_self]⟩

theorem two_teeth {n K : Nat} (pos : 0 < n) (a b : Nat → Nat) (two : 2 ≤ K) {w : List Bool}
    {c : Place} (closed : Closed K c) (win : Open K (play (teeth n a b) w c)) (start : Place) :
    ∃ w', turns w' ≤ K-2 ∧ Open K (play (teeth n a b) w' start) :=
  few_turns (teeth_ring pos a b) two closed win start

/-! ## The nested ring

The marks stand in the order l_K, ..., l_2, l_1, r_1, r_2, ..., r_K. Claws are
numbered from 0 here, so claw c has its left mark at K-1-c and its right mark
at K+c. Neighbouring claws open on different sides. -/

/-- Claw c opens at its right mark. -/
def side (v : Bool) (c : Nat) : Bool := (c % 2 == 1) == v

def mark (K : Nat) (right : Bool) (c : Nat) : Nat := if right then K+c else K-1-c

/-- `nested K true` is the ring of the note. `nested K false` has the opening
and closing teeth exchanged. -/
def nested (K : Nat) (v : Bool) : Marks :=
  teeth (2*K) (fun c => mark K (side v c) c) (fun c => mark K (!side v c) c)

theorem nested_ring {K : Nat} (two : 2 ≤ K) (v : Bool) : Ring (2*K) (nested K v) :=
  teeth_ring (by omega) _ _

/-- Which mark stands at stop x. -/
theorem nested_at {K c : Nat} (v : Bool) {x y : Int} (z : Int) (hc : c < K)
    (hx : x = y + (2*K:Nat)*z) (lo : 0 ≤ y) (hi : y < 2*K) : nested K v c x =
      if y = K-1-c then some (!side v c) else if y = K+c then some (side v c) else none := by
  have e : x % (2*K:Nat) = y := by
    rw [hx,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo (by omega)]
  simp only [nested,teeth,e,mark]
  cases side v c <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  · by_cases a : y = K-1-c
    · rw [if_pos (by omega),if_pos a]
    rw [if_neg (by omega),if_neg a]
    by_cases b : y = K+c
    · rw [if_pos (by omega),if_pos b]
    · rw [if_neg (by omega),if_neg b]
  · by_cases a : y = K-1-c
    · rw [if_neg (by omega),if_pos (by omega),if_pos a]
    rw [if_neg a]
    by_cases b : y = K+c
    · rw [if_pos (by omega),if_pos b]
    · rw [if_neg (by omega),if_neg (by omega),if_neg b]

theorem Grow.toward {hit K p d k l r} (g : Grow hit K p d k l r) (e : Bool) :
    ∃ k, Grow hit K p e k l r := by
  by_cases h : e = d
  · exact ⟨k,h ▸ g⟩
  have : e = !d := by cases d <;> cases e <;> simp_all
  exact ⟨k+1,this ▸ g.turn⟩

/-- Starting in the middle, the claws can be met one after another. -/
theorem nested_plan {K : Nat} (v : Bool) (m : Nat) (hm : m ≤ K) :
    ∃ e k, Grow (nested K v) K K e k (K-m) (K+m) := by
  induction m with
  | zero => exact ⟨true,1,by simpa using Grow.start true⟩
  | succ m ih =>
    obtain ⟨e,k,g⟩ := ih (by omega)
    have R : ∀ j, j < K → nested K v j (K+m) =
        if j = m then some (side v m) else none := by
      intro j hj
      rw [nested_at v (y:=K+m) 0 hj (by omega) (by omega) (by omega),if_neg (by omega)]
      by_cases h : j = m
      · subst h; rw [if_pos rfl,if_pos rfl]
      · rw [if_neg (by omega),if_neg h]
    have L : ∀ j, j < K → nested K v j (K-m-1) =
        if j = m then some (!side v m) else none := by
      intro j hj
      rw [nested_at v (y:=K-m-1) 0 hj (by omega) (by omega) (by omega)]
      by_cases h : j = m
      · subst h; rw [if_pos (by omega),if_pos rfl]
      · rw [if_neg (by omega),if_neg (by omega),if_neg h]
    have eL : (K:Int)-((m+1:Nat):Int) = K-m-1 := by omega
    have eR : (K:Int)+((m+1:Nat):Int) = K+m+1 := by omega
    rw [eL,eR]
    cases s : side v m with
    | true =>
      obtain ⟨k,g⟩ := g.toward true
      have g := (g.right fun j hj _ bad => by
        rw [R j hj,s] at bad; split at bad <;> simp at bad).turn
      refine ⟨_,_,g.left fun j hj no bad => ?_⟩
      rw [L j hj] at bad
      split at bad
      · rename_i h
        subst h
        exact no ⟨K+j,by omega,by omega,by rw [R j hj,if_pos rfl]; simp⟩
      · simp at bad
    | false =>
      obtain ⟨k,g⟩ := g.toward false
      have g := (g.left fun j hj _ bad => by
        rw [L j hj,s] at bad; split at bad <;> simp at bad).turn
      refine ⟨_,_,g.right fun j hj no bad => ?_⟩
      rw [R j hj] at bad
      split at bad
      · rename_i h
        subst h
        exact no ⟨K-j-1,by omega,by omega,by rw [L j hj,if_pos rfl]; simp⟩
      · simp at bad

theorem nested_all {K : Nat} (v : Bool) : ∃ e k, Grow (nested K v) K K e k 0 (2*K) ∧
    ∀ j, j < K → Met (nested K v) 0 (2*K) j := by
  obtain ⟨e,k,g⟩ := nested_plan v K (Nat.le_refl K)
  have a : (K:Int)-K = 0 := by omega
  have b : (K:Int)+K = 2*K := by omega
  rw [a,b] at g
  refine ⟨e,k,g,fun j hj => ⟨K+j,by omega,by omega,?_⟩⟩
  rw [nested_at v (y:=K+j) 0 hj (by omega) (by omega) (by omega),if_neg (by omega),if_pos rfl]
  simp

/-! ## The lower bound -/

/-- Claws nested around the last stop that open on alternate sides need one run
each. -/
theorem chain {hit : Marks} {K : Nat} {p e k l r} (g : Grow hit K p e k l r) (m : Nat)
    (c : Nat → Nat) (L R : Nat → Int) (o : Nat → Bool)
    (alt : ∀ q, q+1 < m → o (q+1) = !o q) (below : ∀ q, q < m → c q < K)
    (near : ∀ q, q < m → L q < p ∧ p ≤ R q)
    (gap : ∀ q, q < m → ∀ x, L q < x → x < R q → hit (c q) x = none)
    (atL : ∀ q, q < m → hit (c q) (L q) = some (!o q))
    (atR : ∀ q, q < m → hit (c q) (R q) = some (o q))
    (outL : ∀ q, q+1 < m → L (q+1) < L q) (outR : ∀ q, q+1 < m → R q < R (q+1)) :
    ∀ q, q < m → (l ≤ L q ∨ R q < r) → q+1 ≤ k ∧ (q+1 = k → e = o q) := by
  have unmet : ∀ {l r q}, q < m → ¬(l ≤ L q ∨ R q < r) → ¬Met hit l r (c q) := by
    rintro l r q hq no ⟨x,a,b,h⟩
    exact h (gap q hq x (by omega) (by omega))
  induction g with
  | start d =>
    intro q hq h
    have := near q hq
    omega
  | @turn d k l r _ ih =>
    intro q hq h
    have := ih q hq h
    exact ⟨by omega,by omega⟩
  | @right k l r g ok ih =>
    intro q hq h
    by_cases old : l ≤ L q ∨ R q < r
    · exact ih q hq old
    have at' : R q = r := by omega
    have opens : o q = true := by
      have := ok (c q) (below q hq) (unmet hq old)
      rw [← at',atR q hq] at this
      cases h : o q <;> simp_all
    cases q with
    | zero => exact ⟨g.bounds.2.2,fun _ => opens.symm⟩
    | succ q =>
      have := ih q (by omega) (Or.inr (by have := outR q hq; omega))
      have other : o q = false := by have := alt q hq; cases h : o q <;> simp_all
      refine ⟨?_,fun _ => opens.symm⟩
      false_or_by_contra
      have := this.2 (by omega)
      simp [other] at this
  | @left k l r g ok ih =>
    intro q hq h
    by_cases old : l ≤ L q ∨ R q < r
    · exact ih q hq old
    have at' : L q = l-1 := by omega
    have opens : o q = false := by
      have := ok (c q) (below q hq) (unmet hq old)
      rw [← at',atL q hq] at this
      cases h : o q <;> simp_all
    cases q with
    | zero => exact ⟨g.bounds.2.2,fun _ => opens.symm⟩
    | succ q =>
      have := ih q (by omega) (Or.inl (by have := outL q hq; omega))
      have other : o q = true := by have := alt q hq; cases h : o q <;> simp_all
      refine ⟨?_,fun _ => opens.symm⟩
      false_or_by_contra
      have := this.2 (by omega)
      simp [other] at this

theorem chain_runs {hit : Marks} {K : Nat} {p e k l r} (g : Grow hit K p e k l r) (m : Nat)
    (c : Nat → Nat) (L R : Nat → Int) (o : Nat → Bool)
    (alt : ∀ q, q+1 < m → o (q+1) = !o q) (below : ∀ q, q < m → c q < K)
    (near : ∀ q, q < m → L q < p ∧ p ≤ R q)
    (gap : ∀ q, q < m → ∀ x, L q < x → x < R q → hit (c q) x = none)
    (atL : ∀ q, q < m → hit (c q) (L q) = some (!o q))
    (atR : ∀ q, q < m → hit (c q) (R q) = some (o q))
    (outL : ∀ q, q+1 < m → L (q+1) < L q) (outR : ∀ q, q+1 < m → R q < R (q+1))
    (all : ∀ j, j < K → Met hit l r j) : m ≤ k := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    obtain ⟨x,a,b,h⟩ := all (c m) (below m (by omega))
    refine (chain g (m+1) c L R o alt below near gap atL atR outL outR m (by omega) ?_).1
    by_cases lo : l ≤ L m
    · exact Or.inl lo
    by_cases hi : R m < r
    · exact Or.inr hi
    exact absurd (gap m (by omega) x (by omega) (by omega)) h

/-- Two claws that each close at the nearest mark on their own side block every
plan. -/
theorem stuck {hit : Marks} {K : Nat} {p e k l r} (g : Grow hit K p e k l r) {u v : Nat}
    {A B : Int} (hu : u < K) (hv : v < K) (hB : B < p) (hA : p ≤ A)
    (atA : hit u A = some false) (atB : hit v B = some false)
    (gap : ∀ x, B < x → x < A → hit u x = none ∧ hit v x = none) : B < l ∧ r ≤ A := by
  induction g with
  | start => exact ⟨hB,hA⟩
  | turn _ ih => exact ih
  | @right _ l r _ ok ih =>
    refine ⟨ih.1,?_⟩
    false_or_by_contra
    have e : r = A := by omega
    subst e
    refine ok u hu ?_ atA
    rintro ⟨x,a,b,h⟩
    exact h (gap x (by omega) b).1
  | @left _ l r _ ok ih =>
    refine ⟨?_,ih.2⟩
    false_or_by_contra
    have e : l-1 = B := by omega
    refine ok v hv ?_ (e ▸ atB)
    rintro ⟨x,a,b,h⟩
    exact h (gap x (by omega) (by omega)).2

theorem side_true (c : Nat) : side true c = decide (c % 2 = 1) := by
  simp only [side]
  by_cases h : c % 2 = 1 <;> simp [h]

theorem side_next (c : Nat) : side true (c+1) = !side true c := by
  rw [side_true,side_true]
  by_cases h : c % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

theorem Grow.move {n K : Nat} {a b : Nat → Nat} {p d k l r} (z : Int)
    (g : Grow (teeth n a b) K p d k l r) :
    Grow (teeth n a b) K (p+n*z) d k (l+n*z) (r+n*z) := by
  have same : ∀ j x, teeth n a b j (x+n*z) = teeth n a b j x := fun j x => by
    simp only [teeth,Int.add_mul_emod_self_left]
  have unmet : ∀ {l r : Int} {j}, ¬Met (teeth n a b) (l+n*z) (r+n*z) j → ¬Met (teeth n a b) l r j := by
    rintro l r j no ⟨x,a,b,h⟩
    exact no ⟨x+n*z,by omega,by omega,by rwa [same]⟩
  induction g with
  | start d => exact .start d
  | turn _ ih => exact ih.turn
  | @right k l r _ ok ih =>
    have e : r+1+n*z = r+n*z+1 := by omega
    rw [e]
    exact ih.right fun j hj no => by rw [same]; exact ok j hj (unmet no)
  | @left k l r _ ok ih =>
    have e : l-1+n*z = l+n*z-1 := by omega
    rw [e]
    refine ih.left fun j hj no => ?_
    rw [← e,same]
    exact ok j hj (unmet no)

local macro "arith" : tactic => `(tactic| first | omega | (dsimp only at *; omega))

/-- The bound for a last stop in the first turn. -/
theorem nested_core {K : Nat} (two : 2 ≤ K) {p d k l r} (g : Grow (nested K true) K p d k l r)
    (all : ∀ j, j < K → Met (nested K true) l r j) (lo : 0 ≤ p) (hi : p < 2*K) : K ≤ k+1 := by
  by_cases half : p ≤ K
  · -- Claws below i have both marks ahead, the others one mark on each side.
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ K-p by arith)
    by_cases one : i ≤ 1
    · have := chain_runs g (K-i) (fun q => i+q) (fun q => K-1-(i+q:Nat)) (fun q => K+(i+q:Nat))
        (fun q => side true (i+q)) (fun q _ => side_next _) (fun q _ => by arith)
        (fun q _ => by arith) (fun q hq x a b => ?_) (fun q hq => ?_) (fun q hq => ?_)
        (fun q _ => by arith) (fun q _ => by arith) all
      · arith
      · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
          if_neg (by arith),if_neg (by arith)]
      · rw [nested_at true (y:=K-1-(i+q:Nat)) 0 (by arith) (by arith) (by arith) (by arith),
          if_pos rfl]
      · rw [nested_at true (y:=K+(i+q:Nat)) 0 (by arith) (by arith) (by arith) (by arith),
          if_neg (by arith),if_pos rfl]
    by_cases most : K ≤ i+1
    · have := chain_runs g i (fun q => i-1-q) (fun q => (i-1-q:Nat)-K) (fun q => K-1-(i-1-q:Nat))
        (fun q => !side true (i-1-q)) (fun q hq => ?_) (fun q _ => by arith)
        (fun q _ => by arith) (fun q hq x a b => ?_) (fun q hq => ?_) (fun q hq => ?_)
        (fun q _ => by arith) (fun q _ => by arith) all
      · arith
      · have e : i-1-q = i-1-(q+1)+1 := by arith
        show (!side true (i-1-(q+1))) = !!side true (i-1-q)
        rw [e,side_next,Bool.not_not]
      · by_cases neg : x < 0
        · rw [nested_at true (y:=x+2*K) (-1) (by arith) (by arith) (by arith) (by arith),
            if_neg (by arith),if_neg (by arith)]
        · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
            if_neg (by arith),if_neg (by arith)]
      · rw [nested_at true (y:=K+(i-1-q:Nat)) (-1) (by arith) (by arith) (by arith) (by arith),
          if_neg (by arith),if_pos rfl,Bool.not_not]
      · rw [nested_at true (y:=K-1-(i-1-q:Nat)) 0 (by arith) (by arith) (by arith) (by arith),
          if_pos rfl]
    obtain ⟨w,hw,odd⟩ : ∃ w, (w = i ∨ w = i+1) ∧ w % 2 = 1 := by
      by_cases h : i % 2 = 1
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨i+1,Or.inr rfl,by arith⟩
    have block := stuck g (u:=1) (v:=w) (A:=K-1-1) (B:=K-1-w) (by arith) (by arith) (by arith)
      (by arith) ?_ ?_ fun x a b => ⟨?_,?_⟩
    · obtain ⟨x,a,b,h⟩ := all 1 (by arith)
      refine absurd ?_ h
      rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
        if_neg (by arith),if_neg (by arith)]
    · rw [nested_at true (y:=K-1-1) 0 (by arith) (by arith) (by arith) (by arith),
        if_pos (by arith)]
      rfl
    · rw [nested_at true (y:=K-1-w) 0 (by arith) (by arith) (by arith) (by arith),
        if_pos rfl,side_true]
      simp [odd]
    · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
        if_neg (by arith),if_neg (by arith)]
    · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
        if_neg (by arith),if_neg (by arith)]
  obtain ⟨i,hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p-K by arith)
  by_cases most : K ≤ i+1
  · have := chain_runs g (K-1) (fun q => K-2-q) (fun q => K+(K-2-q:Nat))
      (fun q => 3*K-1-(K-2-q:Nat)) (fun q => !side true (K-2-q)) (fun q hq => ?_)
      (fun q _ => by arith) (fun q _ => by arith) (fun q hq x a b => ?_) (fun q hq => ?_)
      (fun q hq => ?_) (fun q _ => by arith) (fun q _ => by arith) all
    · arith
    · have e : K-2-q = K-2-(q+1)+1 := by arith
      show (!side true (K-2-(q+1))) = !!side true (K-2-q)
      rw [e,side_next,Bool.not_not]
    · by_cases big : 2*K ≤ x
      · rw [nested_at true (y:=x-2*K) 1 (by arith) (by arith) (by arith) (by arith),
          if_neg (by arith),if_neg (by arith)]
      · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
          if_neg (by arith),if_neg (by arith)]
    · rw [nested_at true (y:=K+(K-2-q:Nat)) 0 (by arith) (by arith) (by arith) (by arith),
        if_neg (by arith),if_pos rfl,Bool.not_not]
    · rw [nested_at true (y:=K-1-(K-2-q:Nat)) 1 (by arith) (by arith) (by arith) (by arith),
        if_pos rfl]
  obtain ⟨w,hw,even⟩ : ∃ w, (w = i ∨ w = i+1) ∧ w % 2 = 0 := by
    by_cases h : i % 2 = 0
    · exact ⟨i,Or.inl rfl,h⟩
    · exact ⟨i+1,Or.inr rfl,by arith⟩
  have block := stuck g (u:=w) (v:=0) (A:=K+w) (B:=K) (by arith) (by arith) (by arith)
    (by arith) ?_ ?_ fun x a b => ⟨?_,?_⟩
  · obtain ⟨x,a,b,h⟩ := all 0 (by arith)
    refine absurd ?_ h
    rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
      if_neg (by arith),if_neg (by arith)]
  · rw [nested_at true (y:=K+w) 0 (by arith) (by arith) (by arith) (by arith),
      if_neg (by arith),if_pos rfl,side_true]
    simp [even]
  · rw [nested_at true (y:=K) 0 (by arith) (by arith) (by arith) (by arith),
      if_neg (by arith),if_pos (by arith)]
    rfl
  · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
      if_neg (by arith),if_neg (by arith)]
  · rw [nested_at true (y:=x) 0 (by arith) (by arith) (by arith) (by arith),
      if_neg (by arith),if_neg (by arith)]

/-- Every plan for the nested ring has at least K-1 runs. -/
theorem nested_runs {K : Nat} (two : 2 ≤ K) {p d k l r} (g : Grow (nested K true) K p d k l r)
    (all : ∀ j, j < K → Met (nested K true) l r j) : K ≤ k+1 := by
  have pos : (0:Int) < (2*K:Nat) := by omega
  have at' : p + (2*K:Nat)*(-(p / (2*K:Nat))) = p % (2*K:Nat) := by
    have := Int.emod_def p (2*K:Nat)
    rw [Int.mul_neg]
    omega
  have lo := Int.emod_nonneg p (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos p pos
  refine nested_core two (Grow.move (-(p / (2*K:Nat))) g) (fun j hj => ?_) (by omega) (by omega)
  obtain ⟨x,a,b,h⟩ := all j hj
  refine ⟨x+(2*K:Nat)*(-(p / (2*K:Nat))),by omega,by omega,?_⟩
  simpa only [nested,teeth,Int.add_mul_emod_self_left] using h

/-! ## The nested ring needs K-2 changes of direction -/

/-- Exchanging the two kinds of teeth exchanges open and closed. -/
theorem play_not {K : Nat} (pos : 0 < K) (w : List Bool) (x : Int) (s : Nat → Bool) (j : Nat) :
    (play (nested K false) w (x,fun j => !s j)).2 j = !(play (nested K true) w (x,s)).2 j := by
  have swap : ∀ j x b, (nested K false j x).getD (!b) = !(nested K true j x).getD b := by
    intro j x b
    have ne : mark K (side true j) j ≠ mark K (!side true j) j := by
      cases side true j <;> simp only [mark,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_true,if_false] <;> exact fun h => by omega
    have s : side false j = !side true j := by
      simp only [side]
      cases (j % 2 == 1) <;> rfl
    simp only [nested,teeth,s,Bool.not_not]
    by_cases a : x % (2*K:Nat) = mark K (side true j) j
    · rw [if_neg (by omega),if_pos a,if_pos a]; rfl
    · rw [if_neg a]
      by_cases c : x % (2*K:Nat) = mark K (!side true j) j
      · rw [if_pos c,if_neg a,if_pos c]; rfl
      · rw [if_neg c,if_neg a,if_neg c]; rfl
  induction w generalizing x s with
  | nil => rfl
  | cons d w ih =>
    cases d with
    | true =>
      show (play (nested K false) w (x+1,fun j => (nested K false j x).getD (!s j))).2 j = _
      simp only [swap]
      exact ih _ _
    | false =>
      show (play (nested K false) w (x-1,fun j => (nested K false j (x-1)).getD (!s j))).2 j = _
      simp only [swap]
      exact ih _ _

/-- **Some ring needs them all.** For every K from 2 on, the nested ring has one
opening and one closing tooth on each claw. Every start can close all claws and
every start can open them with at most K-2 changes of direction. With all claws
closed no play with fewer changes of direction opens them, wherever it starts. -/
theorem sharp {K : Nat} (two : 2 ≤ K) :
    (∀ c, ∃ w, Closed K (play (nested K true) w c)) ∧
    (∀ c, ∃ w, turns w ≤ K-2 ∧ Open K (play (nested K true) w c)) ∧
    ∀ c w, Closed K c → Open K (play (nested K true) w c) → K-2 ≤ turns w := by
  refine ⟨fun c => ?_,fun c => ?_,fun c w shut win => ?_⟩
  · obtain ⟨e,k,g,all⟩ := nested_all (K:=K) false
    obtain ⟨w,_,win⟩ := from_anywhere (nested_ring two false) g all c.1 (fun j => !c.2 j)
    refine ⟨w,fun j hj => ?_⟩
    have := win j hj
    rw [play_not (by omega)] at this
    cases h : (play (nested K true) w c).2 j
    · rfl
    · have same : (play (nested K true) w (c.1,c.2)).2 j = true := h
      rw [same] at this
      exact absurd this (by decide)
  · obtain ⟨e,k,g,all⟩ := nested_all (K:=K) true
    obtain ⟨p,e,k,l,r,g,hk,all⟩ := short_plan two g all
    obtain ⟨w,t,win⟩ := from_anywhere (nested_ring two true) g all c.1 c.2
    exact ⟨w,by omega,win⟩
  · obtain ⟨p,e,k,l,r,g,hk,all⟩ := plan_of_win (by omega) (x:=c.1) (s:=c.2) shut win
    have := nested_runs two g all
    omega

/-! ## Two small checks -/

/-- The nested ring with five claws, opened with three changes of direction from
the stop where the written solution begins. -/
example : let w := List.replicate 9 true ++ List.replicate 7 false ++
      List.replicate 5 true ++ List.replicate 3 false
    turns w = 3 ∧ ∀ j, j < 5 → (play (nested 5 true) w (0,fun _ => false)).2 j = true := by
  decide

/-- Some rings cannot be solved. If each of two marks opens one claw and closes
the other, then after the first click exactly one claw is open. -/
theorem opposed (w : List Bool) (d : Bool) (c : Place) :
    let hit := teeth 2 (fun j => j) (fun j => 1-j)
    (play hit (d::w) c).2 0 = !(play hit (d::w) c).2 1 := by
  intro hit
  have one : ∀ x b b', (hit 0 x).getD b = !(hit 1 x).getD b' := by
    intro x b b'
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h|h <;> simp [hit,teeth,h]
  induction w generalizing d c with
  | nil => cases d <;> exact one _ _ _
  | cons e _ ih => exact ih e (click hit d c)

end ClawRing
