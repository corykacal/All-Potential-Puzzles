-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairSolids

/-!
Puzzles in which parts can be taken away.

A puzzle with removals has positions, moves, and for every part `v` and position `x` the position `x - v`
in which `v` has been sent away. The law of removal says that what is possible stays possible when a part
is sent away (`Puzzle.Lawful`).

What is proved:

* `lawful_of_box`, `reversible_of_box`, `single_of_box`: every box whose parts can really leave obeys the
  law, its moves are reversible, and if single parts move, parts leave one at a time.
* `walk_main`, `to_sit`, `sound`: the other direction at the level of rules. Every finite reversible puzzle that obeys
  the law and lets parts leave one at a time is played by a list of rules "at least one of these parts is
  not at a bad place", with the same number of moves and nothing else possible.
* `aim_all` and the lemmas before it: each such rule is a chain of hidden bars with at most three places,
  and all settings of the bars over one setting of the other parts are joined.
* `fits_iff`: these bars and parts obey rules about pairs of parts as PairSolids.lean needs them.

Not finished: the last theorem, which puts these pieces together and says "a finite puzzle is a box of
solids in which gone parts are really gone exactly when it obeys the law". The full argument is written in
research/apart/universal_take_apart.md.
-/

namespace TakeApart

/-! ### Rules: at least one choice is true -/

/-- A list of rules about main parts. Rule `r` offers the choice "part `i` is not at a bad place" for
every part that it names. A part that is gone is at no place. -/
structure Written (I C : Type) where
  place : I → Int → Prop
  names : C → I → Prop
  bad : C → I → Int → Prop

variable {I C : Type} {K : Nat}

/-- Choice `i` of rule `r` is true. -/
def Written.Choice (W : Written I C) (m : I → Option Int) (r : C) (i : I) : Prop :=
  W.names r i ∧ ∀ z, m i = some z → ¬ W.bad r i z

structure Written.Legal (W : Written I C) (m : I → Option Int) : Prop where
  place : ∀ i z, m i = some z → W.place i z
  rule : ∀ r, ∃ i, W.Choice m r i

/-- Two legal settings such that every rule has a choice that is true in both. -/
structure Written.Joint (W : Written I C) (m n : I → Option Int) : Prop where
  first : W.Legal m
  second : W.Legal n
  both : ∀ r, ∃ i, W.Choice m r i ∧ W.Choice n r i

/-! ### Two chains of bars for every rule -/

/-- The hidden bars. -/
inductive Bar (C : Type) (K : Nat)
  | sel (r : C)
  | ask (r : C) (c : Bool) (j : Fin K)
  | pass (r : C) (c : Bool) (j : Fin K)

def bit (c : Bool) : Int := if c then 1 else 0

open Bar

/-- The rules for the bars. Each of them is about one bar `ask` and one other part. A bar `ask` is
idle at 1. At 0 it stands for its own choice, and at 2 it passes the question on. -/
structure Fits (W : Written I C) (at_ : Fin K → I) (m : I → Option Int) (b : Bar C K → Int) : Prop where
  place : ∀ i z, m i = some z → W.place i z
  selAt : ∀ r, b (sel r) = 0 ∨ b (sel r) = 1
  askAt : ∀ r c j, b (ask r c j) = 0 ∨ b (ask r c j) = 1 ∨ b (ask r c j) = 2
  passAt : ∀ r c j, b (pass r c j) = 0 ∨ b (pass r c j) = 1
  name : ∀ r c j, b (ask r c j) = 0 → W.names r (at_ j)
  last : ∀ r c j, b (ask r c j) = 2 → j.val + 1 < K
  head : ∀ r c j, j.val = 0 → b (ask r c j) = 1 → b (sel r) ≠ bit c
  true_ : ∀ r c j, b (ask r c j) = 0 → ∀ z, m (at_ j) = some z → ¬ W.bad r (at_ j) z
  on : ∀ r c j, b (ask r c j) = 2 → b (pass r c j) ≠ 0
  next : ∀ r c j k, k.val = j.val + 1 → b (pass r c j) = 1 → b (ask r c k) ≠ 1

/-- One bar moves by one place. -/
def BarStep (b d : Bar C K → Int) : Prop :=
  ∃ x, (d x = b x + 1 ∨ d x = b x - 1) ∧ ∀ y, y ≠ x → d y = b y

/-- Bars move one after the other and the main parts rest. -/
inductive Quiet (W : Written I C) (at_ : Fin K → I) (m : I → Option Int) (b : Bar C K → Int) :
    (Bar C K → Int) → Prop
  | stay : Fits W at_ m b → Quiet W at_ m b b
  | step {d e} : Quiet W at_ m b d → BarStep d e → Fits W at_ m e → Quiet W at_ m b e

variable {W : Written I C} {at_ : Fin K → I} {m n : I → Option Int} {b d e : Bar C K → Int}

theorem Quiet.trans (h : Quiet W at_ m b d) (g : Quiet W at_ m d e) : Quiet W at_ m b e := by
  induction g with
  | stay _ => exact h
  | step _ s f ih => exact .step ih s f

theorem Quiet.fits (h : Quiet W at_ m b d) : Fits W at_ m d := by
  cases h <;> assumption

theorem Quiet.first (h : Quiet W at_ m b d) : Fits W at_ m b := by
  induction h with
  | stay f => exact f
  | step _ _ _ ih => exact ih

theorem BarStep.symm (h : BarStep b d) : BarStep d b := by
  obtain ⟨x, o, r⟩ := h
  exact ⟨x, by omega, fun y ne => (r y ne).symm⟩

theorem Quiet.symm (h : Quiet W at_ m b d) : Quiet W at_ m d b := by
  induction h with
  | stay f => exact .stay f
  | step g s f ih => exact (Quiet.step (.stay f) s.symm g.fits).trans ih

open Classical in
/-- The bar `x` is set to `v`. -/
noncomputable def put (b : Bar C K → Int) (x : Bar C K) (v : Int) : Bar C K → Int :=
  fun y => if y = x then v else b y

theorem put_same (b : Bar C K → Int) (x : Bar C K) (v : Int) : put b x v x = v := if_pos rfl

theorem put_other (b : Bar C K → Int) {x y : Bar C K} (v : Int) (h : y ≠ x) : put b x v y = b y :=
  if_neg h

/-- Setting a bar to a place at most one step away. -/
theorem Quiet.put (h : Fits W at_ m b) {x : Bar C K} {v : Int} (f : Fits W at_ m (put b x v))
    (o : v = b x ∨ v = b x + 1 ∨ v = b x - 1) : Quiet W at_ m b (TakeApart.put b x v) := by
  by_cases e : v = b x
  · have : TakeApart.put b x v = b := by
      funext y
      by_cases c : y = x
      · rw [c, put_same, e]
      · rw [put_other _ _ c]
    rw [this]
    exact .stay h
  · exact .step (.stay h) ⟨x, by rw [put_same]; omega, fun y ne => put_other _ _ ne⟩ f

/-- Every rule keeps one true choice while the bars `ask` rest. -/
theorem fits_joint (pos : 0 < K) (f : Fits W at_ m b) (g : Fits W at_ n d)
    (rest : ∀ r c j, d (ask r c j) = b (ask r c j)) :
    ∀ r, ∃ i, W.Choice m r i ∧ W.Choice n r i := by
  intro r
  have here : ∃ c, d (sel r) = bit c := by
    rcases g.selAt r with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨c, hc⟩ := here
  have found : ∃ j, d (ask r c j) = 0 := by
    apply Classical.byContradiction
    intro none
    have all : ∀ k (h : k < K), d (ask r c ⟨k, h⟩) = 2 := by
      intro k
      induction k with
      | zero =>
        intro h
        rcases g.askAt r c ⟨0, h⟩ with q | q | q
        · exact absurd ⟨_, q⟩ none
        · exact absurd hc (g.head r c _ rfl q)
        · exact q
      | succ k ih =>
        intro h
        have q := ih (by omega)
        have p := g.on r c _ q
        have p' : d (pass r c ⟨k, by omega⟩) = 1 := by
          rcases g.passAt r c ⟨k, by omega⟩ with z | z
          · exact absurd z p
          · exact z
        have q' := g.next r c _ ⟨k + 1, h⟩ rfl p'
        rcases g.askAt r c ⟨k + 1, h⟩ with z | z | z
        · exact absurd ⟨_, z⟩ none
        · exact absurd z q'
        · exact z
    have := g.last r c _ (all (K - 1) (by omega))
    simp only at this
    omega
  obtain ⟨j, hj⟩ := found
  have hb := (rest r c j).symm.trans hj
  exact ⟨at_ j, ⟨f.name r c j hb, f.true_ r c j hb⟩, ⟨g.name r c j hj, g.true_ r c j hj⟩⟩

theorem Fits.legal (pos : 0 < K) (f : Fits W at_ m b) : W.Legal m :=
  ⟨f.place, fun r => (fits_joint pos f f (fun _ _ _ => rfl) r).imp fun _ h => h.1⟩

/-! ### Setting one bar -/

theorem ask_ne {r s : C} {c e : Bool} {j k : Fin K} (h : ¬ (r = s ∧ c = e ∧ j = k)) :
    (ask r c j : Bar C K) ≠ ask s e k := fun q => by
  injection q with a b c
  exact h ⟨a, b, c⟩

theorem pass_ne {r s : C} {c e : Bool} {j k : Fin K} (h : ¬ (r = s ∧ c = e ∧ j = k)) :
    (pass r c j : Bar C K) ≠ pass s e k := fun q => by
  injection q with a b c
  exact h ⟨a, b, c⟩

/-- A bar `ask` may take the place `v` when its own conditions hold. -/
theorem put_ask (f : Fits W at_ m b) (r : C) (c : Bool) (j : Fin K) (v : Int)
    (range : v = 0 ∨ v = 1 ∨ v = 2)
    (zero : v = 0 → W.Choice m r (at_ j))
    (one : v = 1 → (j.val = 0 → b (sel r) ≠ bit c) ∧
      ∀ i, j.val = i.val + 1 → b (pass r c i) = 0)
    (two : v = 2 → j.val + 1 < K ∧ b (pass r c j) = 1) :
    Fits W at_ m (put b (ask r c j) v) := by
  have sl : ∀ s, put b (ask r c j) v (sel s) = b (sel s) := fun s => put_other _ _ (by intro h; cases h)
  have ps : ∀ s e k, put b (ask r c j) v (pass s e k) = b (pass s e k) := fun s e k =>
    put_other _ _ (by intro h; cases h)
  have as : ∀ s e k, (r = s ∧ c = e ∧ j = k) ∨ put b (ask r c j) v (ask s e k) = b (ask s e k) := by
    intro s e k
    by_cases h : r = s ∧ c = e ∧ j = k
    · exact .inl h
    · exact .inr (put_other _ _ (ask_ne (fun q => h ⟨q.1.symm, q.2.1.symm, q.2.2.symm⟩)))
  have me : put b (ask r c j) v (ask r c j) = v := put_same _ _ _
  constructor
  · exact f.place
  · intro s; rw [sl]; exact f.selAt s
  · intro s e k
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact range
    · rw [q]; exact f.askAt s e k
  · intro s e k; rw [ps]; exact f.passAt s e k
  · intro s e k
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact fun h => (zero h).1
    · rw [q]; exact f.name s e k
  · intro s e k
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact fun h => (two h).1
    · rw [q]; exact f.last s e k
  · intro s e k
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me, sl]; exact fun z h => (one h).1 z
    · rw [q, sl]; exact f.head s e k
  · intro s e k
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact fun h => (zero h).2
    · rw [q]; exact f.true_ s e k
  · intro s e k
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me, ps]; intro h; have := (two h).2; omega
    · rw [q, ps]; exact f.on s e k
  · intro s e i k hk
    rw [ps]
    rcases as s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; intro h z; have := (one z).2 i hk; omega
    · rw [q]; exact f.next s e i k hk

theorem put_pass (f : Fits W at_ m b) (r : C) (c : Bool) (j : Fin K) (v : Int)
    (range : v = 0 ∨ v = 1)
    (zero : v = 0 → b (ask r c j) ≠ 2)
    (one : v = 1 → ∀ k, k.val = j.val + 1 → b (ask r c k) ≠ 1) :
    Fits W at_ m (put b (pass r c j) v) := by
  have sl : ∀ s, put b (pass r c j) v (sel s) = b (sel s) := fun s => put_other _ _ (by intro h; cases h)
  have as : ∀ s e k, put b (pass r c j) v (ask s e k) = b (ask s e k) := fun s e k =>
    put_other _ _ (by intro h; cases h)
  have ps : ∀ s e k, (r = s ∧ c = e ∧ j = k) ∨ put b (pass r c j) v (pass s e k) = b (pass s e k) := by
    intro s e k
    by_cases h : r = s ∧ c = e ∧ j = k
    · exact .inl h
    · exact .inr (put_other _ _ (pass_ne (fun q => h ⟨q.1.symm, q.2.1.symm, q.2.2.symm⟩)))
  have me : put b (pass r c j) v (pass r c j) = v := put_same _ _ _
  constructor
  · exact f.place
  · intro s; rw [sl]; exact f.selAt s
  · intro s e k; rw [as]; exact f.askAt s e k
  · intro s e k
    rcases ps s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact range
    · rw [q]; exact f.passAt s e k
  · intro s e k; rw [as]; exact f.name s e k
  · intro s e k; rw [as]; exact f.last s e k
  · intro s e k; rw [as, sl]; exact f.head s e k
  · intro s e k; rw [as]; exact f.true_ s e k
  · intro s e k
    rw [as]
    rcases ps s e k with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact fun h z => zero z h
    · rw [q]; exact f.on s e k
  · intro s e i k hk
    rw [as]
    rcases ps s e i with ⟨rfl, rfl, rfl⟩ | q
    · rw [me]; exact fun h => one h k hk
    · rw [q]; exact f.next s e i k hk

theorem bit_inj {c e : Bool} (h : bit c = bit e) : c = e := by
  cases c <;> cases e <;> simp [bit] at h ⊢

theorem put_sel (f : Fits W at_ m b) (r : C) (c : Bool)
    (one : ∀ j : Fin K, j.val = 0 → b (ask r c j) ≠ 1) :
    Fits W at_ m (put b (sel r) (bit c)) := by
  have as : ∀ s e k, put b (sel r) (bit c) (ask s e k) = b (ask s e k) := fun s e k =>
    put_other _ _ (by intro h; cases h)
  have ps : ∀ s e k, put b (sel r) (bit c) (pass s e k) = b (pass s e k) := fun s e k =>
    put_other _ _ (by intro h; cases h)
  have sl : ∀ s, (r = s) ∨ put b (sel r) (bit c) (sel s) = b (sel s) := by
    intro s
    by_cases h : r = s
    · exact .inl h
    · exact .inr (put_other _ _ (fun q => h (by injection q with q; exact q.symm)))
  have me : put b (sel r) (bit c) (sel r) = bit c := put_same _ _ _
  constructor
  · exact f.place
  · intro s
    rcases sl s with rfl | q
    · rw [me]; cases c <;> simp [bit]
    · rw [q]; exact f.selAt s
  · intro s e k; rw [as]; exact f.askAt s e k
  · intro s e k; rw [ps]; exact f.passAt s e k
  · intro s e k; rw [as]; exact f.name s e k
  · intro s e k; rw [as]; exact f.last s e k
  · intro s e k hk
    rw [as]
    rcases sl s with rfl | q
    · rw [me]
      intro h z
      exact one k hk (by rw [bit_inj z]; exact h)
    · rw [q]; exact f.head s e k hk
  · intro s e k; rw [as]; exact f.true_ s e k
  · intro s e k; rw [as, ps]; exact f.on s e k
  · intro s e i k hk; rw [as, ps]; exact f.next s e i k hk

/-! ### Pulling a chain back and pointing it at a true choice -/

/-- The bar belongs to the chain `c` of rule `r`. -/
def InChain (r : C) (c : Bool) : Bar C K → Prop
  | sel _ => False
  | ask s e _ => s = r ∧ e = c
  | pass s e _ => s = r ∧ e = c

/-- A chain that is not in use can be pulled back. -/
theorem pull_back (f : Fits W at_ m b) (r : C) (c : Bool) (free : b (sel r) ≠ bit c) :
    ∀ k, k ≤ K → ∃ d, Quiet W at_ m b d ∧ (∀ x, ¬ InChain r c x → d x = b x) ∧
      ∀ j : Fin K, j.val < k → d (ask r c j) = 1 ∧ d (pass r c j) = 0 := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨b, .stay f, fun _ _ => rfl, fun j h => absurd h (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨d, q, same, done⟩ := ih (by omega)
    have g := q.fits
    let j : Fin K := ⟨k, hk⟩
    have g1 : Fits W at_ m (put d (ask r c j) 1) := by
      refine put_ask g r c j 1 (by omega) (by omega) (fun _ => ⟨fun _ => ?_, fun i hi => ?_⟩) (by omega)
      · rw [same (sel r) (by exact id)]; exact free
      · exact (done i (by show i.val < k; have : j.val = k := rfl; omega)).2
    have q1 := Quiet.put g g1 (by have := g.askAt r c j; omega)
    have g2 : Fits W at_ m (put (put d (ask r c j) 1) (pass r c j) 0) := by
      refine put_pass g1 r c j 0 (by omega) (fun _ => ?_) (by omega)
      rw [put_same]; omega
    have q2 := Quiet.put g1 g2 (by have := g1.passAt r c j; omega)
    refine ⟨_, (q.trans q1).trans q2, ?_, ?_⟩
    · intro x hx
      rw [put_other _ _ (by rintro rfl; exact hx ⟨rfl, rfl⟩),
        put_other _ _ (by rintro rfl; exact hx ⟨rfl, rfl⟩)]
      exact same x hx
    · intro i hi
      by_cases e : i = j
      · subst e
        rw [put_same, put_other _ _ (by intro h; cases h), put_same]
        exact ⟨rfl, rfl⟩
      · have lt : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          omega
        rw [put_other _ _ (by intro h; cases h), put_other _ _ (ask_ne fun h => e h.2.2),
          put_other _ _ (pass_ne fun h => e h.2.2), put_other _ _ (by intro h; cases h)]
        exact done i lt

/-- The places of a chain that points at choice `j`. -/
def askAim (j i : Fin K) : Int := if i.val < j.val then 2 else if i = j then 0 else 1

def passAim (j i : Fin K) : Int := if i.val < j.val then 1 else 0

/-- An idle chain can be pointed at any true choice. -/
theorem point_at (f : Fits W at_ m b) (r : C) (c : Bool) (j : Fin K) (true_ : W.Choice m r (at_ j))
    (idle : ∀ i : Fin K, b (ask r c i) = 1 ∧ b (pass r c i) = 0) :
    ∀ k, k ≤ j.val → ∃ d, Quiet W at_ m b d ∧ (∀ x, ¬ InChain r c x → d x = b x) ∧
      ∀ i : Fin K, (j.val - k ≤ i.val → d (ask r c i) = askAim j i ∧ d (pass r c i) = passAim j i) ∧
        (i.val < j.val - k → d (ask r c i) = 1 ∧ d (pass r c i) = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    have g : Fits W at_ m (put b (ask r c j) 0) :=
      put_ask f r c j 0 (by omega) (fun _ => true_) (by omega) (by omega)
    refine ⟨_, Quiet.put f g (by rw [(idle j).1]; omega), ?_, ?_⟩
    · intro x hx
      exact put_other _ _ (by rintro rfl; exact hx ⟨rfl, rfl⟩)
    · intro i
      unfold askAim passAim
      by_cases e : i = j
      · subst e
        rw [put_same, put_other _ _ (by intro h; cases h), if_neg (by omega), if_pos rfl,
          if_neg (by omega)]
        exact ⟨fun _ => ⟨rfl, (idle i).2⟩, fun h => absurd h (by omega)⟩
      · rw [put_other _ _ (ask_ne fun h => e h.2.2), put_other _ _ (by intro h; cases h)]
        have : i.val ≠ j.val := fun h => e (Fin.ext h)
        refine ⟨fun h => ?_, fun _ => idle i⟩
        rw [if_neg (by omega), if_neg e, if_neg (by omega)]
        exact idle i
  | succ k ih =>
    intro hk
    obtain ⟨d, q, same, done⟩ := ih (by omega)
    have g := q.fits
    let i : Fin K := ⟨j.val - (k + 1), by have := j.isLt; omega⟩
    have hi : i.val = j.val - (k + 1) := rfl
    have g1 : Fits W at_ m (put d (pass r c i) 1) := by
      refine put_pass g r c i 1 (by omega) (by omega) (fun _ t ht => ?_)
      rw [((done t).1 (by omega)).1]
      unfold askAim
      split
      · omega
      · split
        · omega
        · rename_i a b
          exact absurd (Fin.ext (by omega)) b
    have q1 := Quiet.put g g1 (by rw [((done i).2 (by omega)).2]; omega)
    have g2 : Fits W at_ m (put (put d (pass r c i) 1) (ask r c i) 2) := by
      refine put_ask g1 r c i 2 (by omega) (by omega) (by omega) (fun _ => ⟨by omega, ?_⟩)
      rw [put_same]
    have q2 := Quiet.put g1 g2 (by
      rw [put_other _ _ (by intro h; cases h), ((done i).2 (by omega)).1]; omega)
    refine ⟨_, (q.trans q1).trans q2, ?_, ?_⟩
    · intro x hx
      rw [put_other _ _ (by rintro rfl; exact hx ⟨rfl, rfl⟩),
        put_other _ _ (by rintro rfl; exact hx ⟨rfl, rfl⟩)]
      exact same x hx
    · intro t
      by_cases e : t = i
      · subst e
        rw [put_same, put_other _ _ (by intro h; cases h), put_same]
        unfold askAim passAim
        rw [if_pos (by omega), if_pos (by omega)]
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega)⟩
      · have ne : t.val ≠ i.val := fun h => e (Fin.ext h)
        rw [put_other _ _ (ask_ne fun h => e h.2.2), put_other _ _ (by intro h; cases h),
          put_other _ _ (by intro h; cases h), put_other _ _ (pass_ne fun h => e h.2.2)]
        exact ⟨fun h => (done t).1 (by omega), fun h => (done t).2 (by omega)⟩

/-- The normal places of all bars when rule `r` uses its choice `f r`. -/
def aim (f : C → Fin K) : Bar C K → Int
  | sel _ => 0
  | ask r c i => if c then 1 else askAim (f r) i
  | pass r c i => if c then 0 else passAim (f r) i

/-- The rule to which a bar belongs. -/
def Bar.owner : Bar C K → C
  | sel r => r
  | ask r _ _ => r
  | pass r _ _ => r

theorem aim_half (f : C → Fin K) (g : Fits W at_ m b) (r : C) (true_ : W.Choice m r (at_ (f r)))
    (now : b (sel r) = 1) : ∃ d, Quiet W at_ m b d ∧ (∀ x, x.owner ≠ r → d x = b x) ∧
      ∀ x, x.owner = r → d x = aim f x := by
  obtain ⟨b1, q1, s1, h1⟩ := pull_back g r false (by rw [now]; simp [bit]) K (Nat.le_refl _)
  obtain ⟨b2, q2, s2, h2⟩ := point_at q1.fits r false (f r) true_ (fun i => h1 i i.isLt)
    (f r).val (Nat.le_refl _)
  have g3 : Fits W at_ m (put b2 (sel r) (bit false)) := by
    refine put_sel q2.fits r false fun j hj => ?_
    rw [((h2 j).1 (by omega)).1]
    unfold askAim
    split
    · omega
    · split
      · omega
      · rename_i a b
        exact absurd (Fin.ext (by omega)) b
  have q3 := Quiet.put q2.fits g3 (by rw [s2 _ (by exact id), s1 _ (by exact id), now]; simp [bit])
  have zero : put b2 (sel r) (bit false) (sel r) = 0 := by rw [put_same]; rfl
  obtain ⟨b4, q4, s4, h4⟩ := pull_back g3 r true (by rw [zero]; simp [bit]) K (Nat.le_refl _)
  refine ⟨b4, ((q1.trans q2).trans q3).trans q4, ?_, ?_⟩
  · intro x hx
    have out : ∀ c, ¬ InChain r c x := by
      intro c h
      cases x with
      | sel s => exact h
      | ask s e i => exact hx h.1
      | pass s e i => exact hx h.1
    rw [s4 x (out _), put_other _ _ (by rintro rfl; exact hx rfl), s2 x (out _), s1 x (out _)]
  · intro x hx
    cases x with
    | sel s =>
      have same : s = r := hx
      subst same
      rw [s4 _ (by exact id), zero]; rfl
    | ask s e i =>
      have same : s = r := hx
      subst same
      cases e with
      | true => exact (h4 i i.isLt).1
      | false =>
        rw [s4 _ (by simp [InChain]), put_other _ _ (by intro h; cases h)]
        exact ((h2 i).1 (by omega)).1
    | pass s e i =>
      have same : s = r := hx
      subst same
      cases e with
      | true => exact (h4 i i.isLt).2
      | false =>
        rw [s4 _ (by simp [InChain]), put_other _ _ (by intro h; cases h)]
        exact ((h2 i).1 (by omega)).2

theorem aim_one (f : C → Fin K) (g : Fits W at_ m b) (r : C) (true_ : W.Choice m r (at_ (f r))) :
    ∃ d, Quiet W at_ m b d ∧ (∀ x, x.owner ≠ r → d x = b x) ∧ ∀ x, x.owner = r → d x = aim f x := by
  rcases g.selAt r with now | now
  · obtain ⟨b1, q1, s1, h1⟩ := pull_back g r true (by rw [now]; simp [bit]) K (Nat.le_refl _)
    obtain ⟨b2, q2, s2, h2⟩ := point_at q1.fits r true (f r) true_ (fun i => h1 i i.isLt)
      (f r).val (Nat.le_refl _)
    have g3 : Fits W at_ m (put b2 (sel r) (bit true)) := by
      refine put_sel q2.fits r true fun j hj => ?_
      rw [((h2 j).1 (by omega)).1]
      unfold askAim
      split
      · omega
      · split
        · omega
        · rename_i a b
          exact absurd (Fin.ext (by omega)) b
    have q3 := Quiet.put q2.fits g3 (by rw [s2 _ (by exact id), s1 _ (by exact id), now]; simp [bit])
    obtain ⟨b4, q4, s4, h4⟩ := aim_half f g3 r true_ (by rw [put_same]; rfl)
    refine ⟨b4, ((q1.trans q2).trans q3).trans q4, ?_, h4⟩
    intro x hx
    have out : ∀ c, ¬ InChain r c x := by
      intro c h
      cases x with
      | sel s => exact h
      | ask s e i => exact hx h.1
      | pass s e i => exact hx h.1
    rw [s4 x hx, put_other _ _ (by rintro rfl; exact hx rfl), s2 x (out _), s1 x (out _)]
  · exact aim_half f g r true_ now

/-- **All settings of the bars over one setting of the main parts are joined**, and the rules can use
any true choices. -/
theorem aim_all (rs : List C) (all : ∀ r, r ∈ rs) (f : C → Fin K) (g : Fits W at_ m b)
    (true_ : ∀ r, W.Choice m r (at_ (f r))) : Quiet W at_ m b (aim f) := by
  have go : ∀ l : List C, ∃ d, Quiet W at_ m b d ∧ ∀ x : Bar C K, x.owner ∈ l → d x = aim f x := by
    intro l
    induction l with
    | nil => exact ⟨b, .stay g, fun x h => absurd h (List.not_mem_nil _)⟩
    | cons r l ih =>
      obtain ⟨d, q, h⟩ := ih
      obtain ⟨e, q', s, h'⟩ := aim_one f q.fits r (true_ r)
      refine ⟨e, q.trans q', fun x hx => ?_⟩
      by_cases c : x.owner = r
      · exact h' x c
      · rw [s x c]
        rcases List.mem_cons.1 hx with z | z
        · exact absurd z c
        · exact h x z
  obtain ⟨d, q, h⟩ := go rs
  have : d = aim f := funext fun x => h x (all _)
  exact this ▸ q

/-- The normal setting fits. -/
theorem aim_fits (f : C → Fin K) (legal : W.Legal m) (true_ : ∀ r, W.Choice m r (at_ (f r))) :
    Fits W at_ m (aim (K := K) f) := by
  have cases_ : ∀ r c i, (aim f (ask r c i) = 2 ∧ c = false ∧ i.val < (f r).val) ∨
      (aim f (ask r c i) = 0 ∧ c = false ∧ i = f r) ∨
      (aim f (ask r c i) = 1 ∧ (c = true ∨ (f r).val < i.val)) := by
    intro r c i
    cases c with
    | true => exact .inr (.inr ⟨rfl, .inl rfl⟩)
    | false =>
      show (askAim (f r) i = 2 ∧ _) ∨ (askAim (f r) i = 0 ∧ _) ∨ (askAim (f r) i = 1 ∧ _)
      unfold askAim
      by_cases h : i.val < (f r).val
      · rw [if_pos h]; exact .inl ⟨rfl, rfl, h⟩
      · rw [if_neg h]
        by_cases e : i = f r
        · rw [if_pos e]; exact .inr (.inl ⟨rfl, rfl, e⟩)
        · rw [if_neg e]
          have : i.val ≠ (f r).val := fun h => e (Fin.ext h)
          exact .inr (.inr ⟨rfl, .inr (by omega)⟩)
  have passes : ∀ r c i, (aim f (pass r c i) = 1 ∧ c = false ∧ i.val < (f r).val) ∨
      (aim f (pass r c i) = 0 ∧ (c = true ∨ (f r).val ≤ i.val)) := by
    intro r c i
    cases c with
    | true => exact .inr ⟨rfl, .inl rfl⟩
    | false =>
      show (passAim (f r) i = 1 ∧ _) ∨ (passAim (f r) i = 0 ∧ _)
      unfold passAim
      by_cases h : i.val < (f r).val
      · rw [if_pos h]; exact .inl ⟨rfl, rfl, h⟩
      · rw [if_neg h]; exact .inr ⟨rfl, .inr (by omega)⟩
  constructor
  · exact legal.place
  · exact fun _ => .inl rfl
  · intro r c i; rcases cases_ r c i with h | h | h <;> omega
  · intro r c i; rcases passes r c i with h | h <;> omega
  · intro r c i z
    rcases cases_ r c i with h | h | h
    · omega
    · rw [h.2.2]; exact (true_ r).1
    · omega
  · intro r c i z
    have := (f r).isLt
    rcases cases_ r c i with h | h | h <;> omega
  · intro r c i z o
    rcases cases_ r c i with h | h | h
    · omega
    · omega
    · rcases h.2 with h | h
      · rw [h]; show (0 : Int) ≠ 1; omega
      · omega
  · intro r c i z
    rcases cases_ r c i with h | h | h
    · omega
    · rw [h.2.2]; exact (true_ r).2
    · omega
  · intro r c i z
    rcases cases_ r c i with h | h | h
    · rcases passes r c i with p | p
      · omega
      · rcases p.2 with p | p
        · rw [p] at h; exact absurd h.2.1 (by decide)
        · omega
    · omega
    · omega
  · intro r c i k hk p
    rcases passes r c i with q | q
    · rcases cases_ r c k with h | h | h
      · omega
      · omega
      · rcases h.2 with h | h
        · rw [q.2.1] at h; exact absurd h (by decide)
        · omega
    · omega

end TakeApart
namespace TakeApart

variable {V X : Type}

/-! ### Puzzles with removals -/

/-- A puzzle whose parts can be taken away. In a position `x` some parts are still there. The
position `away v x` is `x` with part `v` sent away and nothing else changed. This is a comparison of
positions and not a move. A move may change many parts at once. -/
structure Puzzle (V X : Type) where
  has : X → V → Prop
  away : V → X → X
  move : X → X → Prop
  moves : ∀ {x}, ¬ move x x
  has_away : ∀ {v x w}, has (away v x) w ↔ has x w ∧ w ≠ v
  away_gone : ∀ {v x}, ¬ has x v → away v x = x
  away_comm : ∀ {v w x}, away v (away w x) = away w (away v x)

/-- Every move can be reversed. -/
def Puzzle.Reversible (P : Puzzle V X) : Prop := ∀ {x y}, P.move x y → P.move y x

/-- **The law of removal.** What is possible stays possible when a part is sent away. -/
def Puzzle.Lawful (P : Puzzle V X) : Prop :=
  ∀ {x y} v, P.move x y → P.away v x = P.away v y ∨ P.move (P.away v x) (P.away v y)

/-- A move leaves all parts there, or it takes one part away and changes nothing else, or it brings
one part back and changes nothing else. -/
def Puzzle.OneByOne (P : Puzzle V X) : Prop :=
  ∀ {x y}, P.move x y → (∀ v, P.has x v ↔ P.has y v) ∨
    ∃ v, (P.has x v ∧ y = P.away v x) ∨ (P.has y v ∧ x = P.away v y)

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Walk (P : Puzzle V X) (x : X) : Nat → X → Prop
  | stay : Puzzle.Walk P x 0 x
  | move {k y z} : Puzzle.Walk P x k y → P.move y z → Puzzle.Walk P x (k + 1) z

/-! ### Sending many parts away -/

/-- A type with a list of all its elements. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

section Rest

def Puzzle.keep (P : Puzzle V X) (S : V → Bool) (x : X) : List V → X
  | [] => x
  | v :: l => if S v then Puzzle.keep P S x l else P.away v (Puzzle.keep P S x l)

/-- Only the parts in `S` are kept. -/
def Puzzle.rest [Listed V] (P : Puzzle V X) (S : V → Bool) (x : X) : X := P.keep S x Listed.all

variable {P : Puzzle V X}

theorem has_keep {S : V → Bool} {x : X} {w : V} : ∀ l, P.has (P.keep S x l) w ↔
    P.has x w ∧ (w ∈ l → S w = true) := by
  intro l
  induction l with
  | nil => simp [Puzzle.keep]
  | cons v l ih =>
    unfold Puzzle.keep
    by_cases h : S v
    · rw [if_pos h, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨a, ?_⟩
        rintro (rfl | c)
        · exact h
        · exact b c
      · rintro ⟨a, b⟩
        exact ⟨a, fun c => b (.inr c)⟩
    · rw [if_neg h, P.has_away, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨a, ?_⟩
        rintro (rfl | d)
        · exact absurd rfl c
        · exact b d
      · rintro ⟨a, b⟩
        refine ⟨⟨a, fun c => b (.inr c)⟩, ?_⟩
        rintro rfl
        exact h (b (.inl rfl))

theorem keep_away {S : V → Bool} {x : X} {v : V} : ∀ l,
    P.keep S (P.away v x) l = P.away v (P.keep S x l) := by
  intro l
  induction l with
  | nil => rfl
  | cons w l ih =>
    unfold Puzzle.keep
    split
    · exact ih
    · rw [ih, P.away_comm]

theorem keep_law (law : P.Lawful) {S : V → Bool} {x y : X} (h : x = y ∨ P.move x y) : ∀ l,
    P.keep S x l = P.keep S y l ∨ P.move (P.keep S x l) (P.keep S y l) := by
  intro l
  induction l with
  | nil => exact h
  | cons w l ih =>
    unfold Puzzle.keep
    split
    · exact ih
    · rcases ih with h | h
      · exact .inl (by rw [h])
      · exact law w h

variable [Listed V]

theorem has_rest {S : V → Bool} {x : X} {w : V} :
    P.has (P.rest S x) w ↔ P.has x w ∧ S w = true := by
  unfold Puzzle.rest
  rw [has_keep]
  exact ⟨fun h => ⟨h.1, h.2 (Listed.complete w)⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem rest_law (law : P.Lawful) (S : V → Bool) {x y : X} (h : x = y ∨ P.move x y) :
    P.rest S x = P.rest S y ∨ P.move (P.rest S x) (P.rest S y) := keep_law law h _

theorem rest_self {S : V → Bool} {x : X} (h : ∀ v, P.has x v → S v = true) : P.rest S x = x := by
  have go : ∀ l, P.keep S x l = x := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
      unfold Puzzle.keep
      split
      · exact ih
      · rename_i n
        rw [ih]
        exact P.away_gone fun z => n (h v z)
  exact go _

theorem rest_away {S : V → Bool} {x : X} {v : V} (h : S v = false) :
    P.rest S (P.away v x) = P.rest S x := by
  have : P.rest S (P.away v x) = P.away v (P.rest S x) := keep_away _
  rw [this]
  exact P.away_gone fun z => by
    have := (has_rest.1 z).2
    rw [h] at this
    exact absurd this (by decide)

theorem rest_rest {S T : V → Bool} {x : X} (sub : ∀ v, S v = true → T v = true) :
    P.rest S (P.rest T x) = P.rest S x := by
  have go : ∀ l, P.rest S (P.keep T x l) = P.rest S x := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
      unfold Puzzle.keep
      split
      · exact ih
      · rename_i n
        rw [rest_away, ih]
        cases c : S v with
        | false => rfl
        | true => exact absurd (sub v c) n
  exact go _

/-- Sending one more part away. -/
theorem away_rest {S T : V → Bool} {x : X} {v : V} (h : ∀ w, T w = true ↔ S w = true ∧ w ≠ v) :
    P.away v (P.rest S x) = P.rest T x := by
  have out : T v = false := by
    cases c : T v with
    | false => rfl
    | true => exact absurd rfl ((h v).1 c).2
  rw [← rest_rest (T := S) fun w z => ((h w).1 z).1, ← rest_away out]
  refine (rest_self fun w z => ?_).symm
  have := P.has_away.1 z
  exact (h w).2 ⟨(has_rest.1 this.1).2, this.2⟩

end Rest

/-! ### The rules of a puzzle -/

/-- The hidden main parts: a pointer and two notebooks with one switch for every position. -/
inductive Aux (X : Type)
  | g
  | a (x : X)
  | b (x : X)

/-- The names of the rules. -/
inductive Clause (V X : Type)
  | holdA
  | holdB
  | uniqA (x y : X)
  | uniqB (x y : X)
  | fitA (x : X) (v : V)
  | fitB (x : X) (v : V)
  | swing (x y : X) (U : V → Bool)
  | door (v : V)
  | two (v w : V)
  | leave (x : X) (v : V) (U : V → Bool)

section Rules

variable [Listed V] (P : Puzzle V X)

/-- With the parts `U` there, `x` and `y` are equal or joined by a move. -/
def Good (U : V → Bool) (x y : X) : Prop :=
  P.rest U x = P.rest U y ∨ P.move (P.rest U x) (P.rest U y)

open Classical in
noncomputable def plus (U : V → Bool) (v : V) : V → Bool := fun w => U w || decide (w = v)

open Classical in
noncomputable def minus (U : V → Bool) (v : V) : V → Bool := fun w => U w && !decide (w = v)

omit [Listed V] in
theorem plus_iff {U : V → Bool} {v w : V} : plus U v w = true ↔ U w = true ∨ w = v := by
  simp [plus]

omit [Listed V] in
theorem minus_iff {U : V → Bool} {v w : V} : minus U v w = true ↔ U w = true ∧ w ≠ v := by
  simp [minus]

/-- Part `v` may leave when the other parts that are there are `U`. -/
def Leaves (U : V → Bool) (x : X) (v : V) : Prop := P.move (P.rest (plus U v) x) (P.rest U x)

/-- Which parts a rule names. -/
def named : Clause V X → Aux X ⊕ V → Prop
  | .holdA, .inl .g => True
  | .holdA, .inl (.a _) => True
  | .holdB, .inl .g => True
  | .holdB, .inl (.b _) => True
  | .uniqA x y, .inl (.a z) => z = x ∨ z = y
  | .uniqB x y, .inl (.b z) => z = x ∨ z = y
  | .fitA x _, .inl (.a z) => z = x
  | .fitA _ v, .inr w => w = v
  | .fitB x _, .inl (.b z) => z = x
  | .fitB _ v, .inr w => w = v
  | .swing _ _ _, .inl .g => True
  | .swing x _ _, .inl (.a z) => z = x
  | .swing _ y _, .inl (.b z) => z = y
  | .swing _ _ U, .inr w => U w = true
  | .door _, .inl .g => True
  | .door v, .inr w => w = v
  | .two v u, .inr w => w = v ∨ w = u
  | .leave x _ _, .inl (.a z) => z = x
  | .leave _ v U, .inr w => w = v ∨ U w = true
  | _, _ => False

/-- The places at which the choice of this part is not true. A visible part is at home at 2 and at
the door at 3. -/
def wrong : Clause V X → Aux X ⊕ V → Int → Prop
  | .holdA, .inl .g, z => z ≠ 2
  | .holdA, .inl (.a _), z => z ≠ 1
  | .holdB, .inl .g, z => z ≠ 0
  | .holdB, .inl (.b _), z => z ≠ 1
  | .uniqA x y, .inl (.a _), z => x ≠ y ∧ z = 1
  | .uniqB x y, .inl (.b _), z => x ≠ y ∧ z = 1
  | .fitA x v, .inl (.a _), z => ¬ P.has x v ∧ z = 1
  | .fitA x v, .inr _, _ => ¬ P.has x v
  | .fitB x v, .inl (.b _), z => ¬ P.has x v ∧ z = 1
  | .fitB x v, .inr _, _ => ¬ P.has x v
  | .swing x y U, .inl .g, z => ¬ Good P U x y ∧ z = 1
  | .swing x y U, .inl (.a _), z => ¬ Good P U x y ∧ z = 1
  | .swing x y U, .inl (.b _), z => ¬ Good P U x y ∧ z = 1
  | .swing x y U, .inr _, _ => ¬ Good P U x y
  | .door _, .inl .g, z => z ≠ 0
  | .door _, .inr _, z => z = 3
  | .two v w, .inr _, z => v ≠ w ∧ z = 3
  | .leave x v U, .inl (.a _), z => ¬ Leaves P U x v ∧ U v = false ∧ z = 1
  | .leave x v U, .inr w, z => ¬ Leaves P U x v ∧ U v = false ∧ (w = v → z = 3)
  | _, _, _ => False

def spot : Aux X ⊕ V → Int → Prop
  | .inl .g, z => 0 ≤ z ∧ z ≤ 2
  | .inl (.a _), z => 0 ≤ z ∧ z ≤ 1
  | .inl (.b _), z => 0 ≤ z ∧ z ≤ 1
  | .inr _, z => 2 ≤ z ∧ z ≤ 3

/-- All rules of the puzzle. -/
def rules : Written (Aux X ⊕ V) (Clause V X) where
  place := spot
  names := named
  bad := wrong P

end Rules

/-! ### Settings of the main parts -/

open Classical in
/-- The setting with the pointer at `p`, the notebooks showing `A` and `B`, and the visible parts
at `w`. -/
noncomputable def setting (p : Int) (A B : Option X) (w : V → Option Int) : Aux X ⊕ V → Option Int
  | .inl .g => some p
  | .inl (.a x) => some (if A = some x then 1 else 0)
  | .inl (.b x) => some (if B = some x then 1 else 0)
  | .inr v => w v

/-- The parts that are still there. -/
def there (w : V → Option Int) : V → Bool := fun v => (w v).isSome

theorem there_iff {w : V → Option Int} {v : V} : there w v = true ↔ ∃ z, w v = some z := by
  unfold there
  cases w v <;> simp

section Settings

variable [Listed V] {P : Puzzle V X} {p q : Int} {A B A' B' : Option X} {w u : V → Option Int}

/-- What the rules say about a setting. -/
structure Nice (P : Puzzle V X) (p : Int) (A B : Option X) (w : V → Option Int) : Prop where
  range : 0 ≤ p ∧ p ≤ 2
  first : p = 2 ∨ ∃ x, A = some x
  second : p = 0 ∨ ∃ x, B = some x
  fitA : ∀ x v, A = some x → there w v = true → P.has x v
  fitB : ∀ x v, B = some x → there w v = true → P.has x v
  swing : ∀ x y, p = 1 → A = some x → B = some y → Good P (there w) x y
  stand : ∀ v z, w v = some z → z = 2 ∨ z = 3
  door : ∀ v, w v = some 3 → p = 0
  two : ∀ v u, w v = some 3 → w u = some 3 → v = u
  leave : ∀ x v, A = some x → w v = some 3 → Leaves P (minus (there w) v) x v

theorem good_sub (law : P.Lawful) {S U : V → Bool} {x y : X} (sub : ∀ v, U v = true → S v = true)
    (h : Good P S x y) : Good P U x y := by
  have := rest_law law U h
  rwa [rest_rest sub, rest_rest sub] at this

theorem leaves_sub (law : P.Lawful) {S U : V → Bool} {x : X} {v : V}
    (sub : ∀ w, U w = true → S w = true) (out : S v = false) (here : P.has x v)
    (h : Leaves P S x v) : Leaves P U x v := by
  have out' : U v = false := by
    cases c : U v with
    | false => rfl
    | true => rw [sub v c] at out; exact absurd out (by decide)
  have := rest_law law (plus U v) (.inr h)
  have e : P.rest (plus U v) (P.rest S x) = P.rest U x := by
    have a : P.away v (P.rest (plus S v) x) = P.rest S x := away_rest fun w => by
      rw [plus_iff]
      constructor
      · intro hs
        exact ⟨.inl hs, by rintro rfl; rw [out] at hs; exact absurd hs (by decide)⟩
      · rintro ⟨h | h, n⟩
        · exact h
        · exact absurd h n
    have b : P.away v (P.rest (plus U v) x) = P.rest U x := away_rest fun w => by
      rw [plus_iff]
      constructor
      · intro hs
        exact ⟨.inl hs, by rintro rfl; rw [out'] at hs; exact absurd hs (by decide)⟩
      · rintro ⟨h | h, n⟩
        · exact h
        · exact absurd h n
    have c : P.rest (plus U v) (P.away v (P.rest (plus S v) x)) =
        P.away v (P.rest (plus U v) (P.rest (plus S v) x)) := keep_away _
    rw [← a, c, rest_rest (fun w z => plus_iff.2 ((plus_iff.1 z).imp (sub w) id)), b]
  rw [rest_rest (fun w z => plus_iff.2 ((plus_iff.1 z).imp (sub w) id)), e] at this
  rcases this with h | h
  · have z : P.has (P.rest (plus U v) x) v := has_rest.2 ⟨here, plus_iff.2 (.inr rfl)⟩
    rw [h] at z
    have := (has_rest.1 z).2
    rw [out'] at this
    exact absurd this (by decide)
  · exact h

omit [Listed V] in
open Classical in
theorem setting_a {x : X} : setting p A B w (.inl (.a x)) = some 1 ↔ A = some x := by
  show some (if A = some x then (1 : Int) else 0) = some 1 ↔ _
  split <;> simp_all

omit [Listed V] in
open Classical in
theorem setting_b {x : X} : setting p A B w (.inl (.b x)) = some 1 ↔ B = some x := by
  show some (if B = some x then (1 : Int) else 0) = some 1 ↔ _
  split <;> simp_all

omit [Listed V] in
open Classical in
theorem setting_a0 {x : X} {z : Int} (h : setting p A B w (.inl (.a x)) = some z) :
    (A = some x ∧ z = 1) ∨ (A ≠ some x ∧ z = 0) := by
  have h : some (if A = some x then (1 : Int) else 0) = some z := h
  split at h
  · rename_i c; cases h; exact .inl ⟨c, rfl⟩
  · rename_i c; cases h; exact .inr ⟨c, rfl⟩

omit [Listed V] in
open Classical in
theorem setting_b0 {x : X} {z : Int} (h : setting p A B w (.inl (.b x)) = some z) :
    (B = some x ∧ z = 1) ∨ (B ≠ some x ∧ z = 0) := by
  have h : some (if B = some x then (1 : Int) else 0) = some z := h
  split at h
  · rename_i c; cases h; exact .inl ⟨c, rfl⟩
  · rename_i c; cases h; exact .inr ⟨c, rfl⟩

/-- A setting that is as the text asks meets all rules. -/
theorem Nice.legal (law : P.Lawful) (h : Nice P p A B w) : (rules P).Legal (setting p A B w) := by
  refine ⟨?_, ?_⟩
  · intro i z e
    match i with
    | .inl .g => cases e; exact h.range
    | .inl (.a x) => show 0 ≤ z ∧ z ≤ 1; rcases setting_a0 e with c | c <;> omega
    | .inl (.b x) => show 0 ≤ z ∧ z ≤ 1; rcases setting_b0 e with c | c <;> omega
    | .inr v => show 2 ≤ z ∧ z ≤ 3; have := h.stand v z e; omega
  · intro r
    match r with
    | .holdA =>
      rcases h.first with c | ⟨x, c⟩
      · exact ⟨.inl .g, trivial, fun z e n => n (by cases e; exact c)⟩
      · exact ⟨.inl (.a x), trivial, fun z e n => n (by
          rcases setting_a0 e with d | d
          · exact d.2
          · exact absurd c d.1)⟩
    | .holdB =>
      rcases h.second with c | ⟨x, c⟩
      · exact ⟨.inl .g, trivial, fun z e n => n (by cases e; exact c)⟩
      · exact ⟨.inl (.b x), trivial, fun z e n => n (by
          rcases setting_b0 e with d | d
          · exact d.2
          · exact absurd c d.1)⟩
    | .uniqA x y =>
      by_cases c : A = some x
      · refine ⟨.inl (.a y), .inr rfl, fun z e n => ?_⟩
        have n : x ≠ y ∧ z = 1 := n
        rcases setting_a0 e with d | d
        · rw [c] at d; exact n.1 (Option.some.inj d.1)
        · omega
      · refine ⟨.inl (.a x), .inl rfl, fun z e n => ?_⟩
        have n : x ≠ y ∧ z = 1 := n
        rcases setting_a0 e with d | d
        · exact c d.1
        · omega
    | .uniqB x y =>
      by_cases c : B = some x
      · refine ⟨.inl (.b y), .inr rfl, fun z e n => ?_⟩
        have n : x ≠ y ∧ z = 1 := n
        rcases setting_b0 e with d | d
        · rw [c] at d; exact n.1 (Option.some.inj d.1)
        · omega
      · refine ⟨.inl (.b x), .inl rfl, fun z e n => ?_⟩
        have n : x ≠ y ∧ z = 1 := n
        rcases setting_b0 e with d | d
        · exact c d.1
        · omega
    | .fitA x v =>
      by_cases c : A = some x
      · refine ⟨.inr v, rfl, fun z e n => ?_⟩
        exact n (h.fitA x v c (there_iff.2 ⟨z, e⟩))
      · refine ⟨.inl (.a x), rfl, fun z e n => ?_⟩
        have n : ¬ P.has x v ∧ z = 1 := n
        rcases setting_a0 e with d | d
        · exact c d.1
        · omega
    | .fitB x v =>
      by_cases c : B = some x
      · refine ⟨.inr v, rfl, fun z e n => ?_⟩
        exact n (h.fitB x v c (there_iff.2 ⟨z, e⟩))
      · refine ⟨.inl (.b x), rfl, fun z e n => ?_⟩
        have n : ¬ P.has x v ∧ z = 1 := n
        rcases setting_b0 e with d | d
        · exact c d.1
        · omega
    | .swing x y U =>
      by_cases c : p = 1
      · by_cases cA : A = some x
        · by_cases cB : B = some y
          · by_cases s : ∀ v, U v = true → there w v = true
            · refine ⟨.inl .g, trivial, fun z _ n => ?_⟩
              have n : ¬ Good P U x y ∧ z = 1 := n
              exact n.1 (good_sub law s (h.swing x y c cA cB))
            · have ⟨v, s⟩ := Classical.not_forall.1 s
              have ⟨s, t⟩ := Classical.not_imp.1 s
              exact ⟨.inr v, s, fun _ e _ => t (there_iff.2 ⟨_, e⟩)⟩
          · refine ⟨.inl (.b y), rfl, fun z e n => ?_⟩
            have n : ¬ Good P U x y ∧ z = 1 := n
            rcases setting_b0 e with d | d
            · exact cB d.1
            · omega
        · refine ⟨.inl (.a x), rfl, fun z e n => ?_⟩
          have n : ¬ Good P U x y ∧ z = 1 := n
          rcases setting_a0 e with d | d
          · exact cA d.1
          · omega
      · refine ⟨.inl .g, trivial, fun z e n => ?_⟩
        have n : ¬ Good P U x y ∧ z = 1 := n
        cases e
        exact c n.2
    | .door v =>
      by_cases c : w v = some 3
      · exact ⟨.inl .g, trivial, fun z e n => n (by cases e; exact h.door v c)⟩
      · refine ⟨.inr v, rfl, fun z e n => ?_⟩
        have n : z = 3 := n
        exact c (by rw [← n]; exact e)
    | .two v u =>
      by_cases c : w v = some 3
      · refine ⟨.inr u, .inr rfl, fun z e n => ?_⟩
        have n : v ≠ u ∧ z = 3 := n
        exact n.1 (h.two v u c (by rw [← n.2]; exact e))
      · refine ⟨.inr v, .inl rfl, fun z e n => ?_⟩
        have n : v ≠ u ∧ z = 3 := n
        exact c (by rw [← n.2]; exact e)
    | .leave x v U =>
      by_cases c : w v = some 3
      · by_cases cA : A = some x
        · by_cases s : ∀ v, U v = true → there w v = true
          · refine ⟨.inl (.a x), rfl, fun z _ n => ?_⟩
            have n : ¬ Leaves P U x v ∧ U v = false ∧ z = 1 := n
            refine n.1 (leaves_sub law (S := minus (there w) v) (fun t z => minus_iff.2 ⟨s t z, ?_⟩)
              ?_ (h.fitA x v cA (there_iff.2 ⟨_, c⟩)) (h.leave x v cA c))
            · rintro rfl
              rw [n.2.1] at z
              exact absurd z (by decide)
            · cases d : minus (there w) v v with
              | false => rfl
              | true => exact absurd rfl (minus_iff.1 d).2
          · have ⟨t, s⟩ := Classical.not_forall.1 s
            have ⟨s, k⟩ := Classical.not_imp.1 s
            exact ⟨.inr t, .inr s, fun _ e _ => k (there_iff.2 ⟨_, e⟩)⟩
        · refine ⟨.inl (.a x), rfl, fun z e n => ?_⟩
          have n : ¬ Leaves P U x v ∧ U v = false ∧ z = 1 := n
          rcases setting_a0 e with d | d
          · exact cA d.1
          · omega
      · refine ⟨.inr v, .inl rfl, fun z e n => ?_⟩
        have n : ¬ Leaves P U x v ∧ U v = false ∧ (v = v → z = 3) := n
        exact c (by rw [← n.2.2 rfl]; exact e)

end Settings

end TakeApart
namespace TakeApart

variable {V X : Type} [Listed V] {P : Puzzle V X} {p q : Int} {A B A' B' : Option X}
  {w u : V → Option Int}

/-! ### One step is no move or one move -/

omit [Listed V] in
/-- What a rule says about two settings with a common true choice. -/
theorem choice_wrong {W : Written (Aux X ⊕ V) (Clause V X)} {m n : Aux X ⊕ V → Option Int} {r}
    (h : ∃ i, W.Choice m r i ∧ W.Choice n r i) : ∃ i, W.names r i ∧
      ∀ z, m i = some z ∨ n i = some z → ¬ W.bad r i z := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i, a.1, fun z e => e.elim (a.2 z) (b.2 z)⟩

abbrev Both (P : Puzzle V X) (p q : Int) (A B A' B' : Option X) (w u : V → Option Int) : Prop :=
  (rules P).Joint (setting p A B w) (setting q A' B' u)

theorem joint_first (h : Both P p q A B A' B' w u) :
    (p = 2 ∧ q = 2) ∨ ∃ x, A = some x ∧ A' = some x := by
  obtain ⟨i, a, b⟩ := choice_wrong (h.both .holdA)
  match i, a with
  | .inl .g, _ =>
    refine .inl ⟨?_, ?_⟩
    · exact Classical.not_not.1 (b p (.inl rfl))
    · exact Classical.not_not.1 (b q (.inr rfl))
  | .inl (.a x), _ =>
    have b : ∀ z, setting p A B w (.inl (.a x)) = some z ∨ setting q A' B' u (.inl (.a x)) = some z →
      ¬ z ≠ 1 := b
    refine .inr ⟨x, ?_, ?_⟩
    · have := Classical.not_not.1 (b _ (.inl rfl))
      exact (setting_a (p := p) (B := B) (w := w)).1 (congrArg some this)
    · have := Classical.not_not.1 (b _ (.inr rfl))
      exact (setting_a (p := q) (B := B') (w := u)).1 (congrArg some this)

theorem joint_second (h : Both P p q A B A' B' w u) :
    (p = 0 ∧ q = 0) ∨ ∃ x, B = some x ∧ B' = some x := by
  obtain ⟨i, a, b⟩ := choice_wrong (h.both .holdB)
  match i, a with
  | .inl .g, _ =>
    refine .inl ⟨?_, ?_⟩
    · exact Classical.not_not.1 (b p (.inl rfl))
    · exact Classical.not_not.1 (b q (.inr rfl))
  | .inl (.b x), _ =>
    have b : ∀ z, setting p A B w (.inl (.b x)) = some z ∨ setting q A' B' u (.inl (.b x)) = some z →
      ¬ z ≠ 1 := b
    refine .inr ⟨x, ?_, ?_⟩
    · have := Classical.not_not.1 (b _ (.inl rfl))
      exact (setting_b (p := p) (A := A) (w := w)).1 (congrArg some this)
    · have := Classical.not_not.1 (b _ (.inr rfl))
      exact (setting_b (p := q) (A := A') (w := u)).1 (congrArg some this)

omit [Listed V] in
theorem on_a {x : X} (h : A = some x ∨ A' = some x) :
    setting p A B w (.inl (.a x)) = some 1 ∨ setting q A' B' u (.inl (.a x)) = some 1 :=
  h.imp setting_a.2 setting_a.2

omit [Listed V] in
theorem on_b {x : X} (h : B = some x ∨ B' = some x) :
    setting p A B w (.inl (.b x)) = some 1 ∨ setting q A' B' u (.inl (.b x)) = some 1 :=
  h.imp setting_b.2 setting_b.2

theorem joint_fitA (h : Both P p q A B A' B' w u) {x : X} {v : V} (a : A = some x ∨ A' = some x)
    (t : there w v = true ∨ there u v = true) : P.has x v := by
  obtain ⟨i, n, b⟩ := choice_wrong (h.both (.fitA x v))
  apply Classical.byContradiction
  intro no
  match i, n with
  | .inl (.a y), n =>
    have n : y = x := n
    subst n
    exact b 1 (on_a a) ⟨no, rfl⟩
  | .inr t', n =>
    have n : t' = v := n
    subst n
    rcases t with t | t
    · obtain ⟨z, e⟩ := there_iff.1 t; exact b z (.inl e) no
    · obtain ⟨z, e⟩ := there_iff.1 t; exact b z (.inr e) no

theorem joint_fitB (h : Both P p q A B A' B' w u) {x : X} {v : V} (a : B = some x ∨ B' = some x)
    (t : there w v = true ∨ there u v = true) : P.has x v := by
  obtain ⟨i, n, b⟩ := choice_wrong (h.both (.fitB x v))
  apply Classical.byContradiction
  intro no
  match i, n with
  | .inl (.b y), n =>
    have n : y = x := n
    subst n
    exact b 1 (on_b a) ⟨no, rfl⟩
  | .inr t', n =>
    have n : t' = v := n
    subst n
    rcases t with t | t
    · obtain ⟨z, e⟩ := there_iff.1 t; exact b z (.inl e) no
    · obtain ⟨z, e⟩ := there_iff.1 t; exact b z (.inr e) no

theorem joint_swing (h : Both P p q A B A' B' w u) {x y : X} {U : V → Bool} (one : p = 1 ∨ q = 1)
    (a : A = some x ∨ A' = some x) (b : B = some y ∨ B' = some y)
    (t : ∀ v, U v = true → there w v = true ∨ there u v = true) : Good P U x y := by
  obtain ⟨i, n, c⟩ := choice_wrong (h.both (.swing x y U))
  apply Classical.byContradiction
  intro no
  match i, n with
  | .inl .g, _ =>
    exact c 1 (one.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)) ⟨no, rfl⟩
  | .inl (.a z), n =>
    have n : z = x := n
    subst n
    exact c 1 (on_a a) ⟨no, rfl⟩
  | .inl (.b z), n =>
    have n : z = y := n
    subst n
    exact c 1 (on_b b) ⟨no, rfl⟩
  | .inr v, n =>
    rcases t v n with t | t
    · obtain ⟨z, e⟩ := there_iff.1 t; exact c z (.inl e) no
    · obtain ⟨z, e⟩ := there_iff.1 t; exact c z (.inr e) no

theorem joint_door (h : Both P p q A B A' B' w u) {v : V} (d : w v = some 3 ∨ u v = some 3) :
    p = 0 ∧ q = 0 := by
  obtain ⟨i, n, b⟩ := choice_wrong (h.both (.door v))
  match i, n with
  | .inl .g, _ =>
    exact ⟨Classical.not_not.1 (b p (.inl rfl)), Classical.not_not.1 (b q (.inr rfl))⟩
  | .inr t, n =>
    have n : t = v := n
    subst n
    exact absurd rfl (b 3 d)

theorem joint_two (h : Both P p q A B A' B' w u) {v t : V} (d : w v = some 3 ∨ u v = some 3)
    (e : w t = some 3 ∨ u t = some 3) : v = t := by
  obtain ⟨i, n, b⟩ := choice_wrong (h.both (.two v t))
  apply Classical.byContradiction
  intro no
  match i, n with
  | .inr s, n =>
    have n : s = v ∨ s = t := n
    rcases n with rfl | rfl
    · exact b 3 d ⟨no, rfl⟩
    · exact b 3 e ⟨no, rfl⟩

theorem joint_leave (h : Both P p q A B A' B' w u) {x : X} {v : V} {U : V → Bool}
    (out : U v = false) (d : w v = some 3 ∨ u v = some 3) (a : A = some x ∨ A' = some x)
    (t : ∀ v, U v = true → (there w v = true ∨ there u v = true)) : Leaves P U x v := by
  obtain ⟨i, n, b⟩ := choice_wrong (h.both (.leave x v U))
  apply Classical.byContradiction
  intro no
  match i, n with
  | .inl (.a z), n =>
    have n : z = x := n
    subst n
    exact b 1 (on_a a) ⟨no, out, rfl⟩
  | .inr s, n =>
    have n : s = v ∨ U s = true := n
    by_cases c : s = v
    · subst c
      exact b 3 d ⟨no, out, fun _ => rfl⟩
    · have k := n.resolve_left c
      rcases t s k with t | t
      · obtain ⟨z, e⟩ := there_iff.1 t; exact b z (.inl e) ⟨no, out, fun h => absurd h c⟩
      · obtain ⟨z, e⟩ := there_iff.1 t; exact b z (.inr e) ⟨no, out, fun h => absurd h c⟩

open Classical in
/-- A legal setting with all hidden parts present is one of the settings above. -/
theorem legal_setting {m : Aux X ⊕ V → Option Int} (h : (rules P).Legal m)
    (here : ∀ j, m (.inl j) ≠ none) : ∃ p A B w, m = setting p A B w := by
  have val : ∀ j, ∃ z, m (.inl j) = some z := fun j => by
    cases e : m (.inl j) with
    | none => exact absurd e (here j)
    | some z => exact ⟨z, rfl⟩
  obtain ⟨p, hp⟩ := val .g
  have one : ∀ (f : X → Aux X), (∀ x z, m (.inl (f x)) = some z → 0 ≤ z ∧ z ≤ 1) →
      (∀ x y, x ≠ y → m (.inl (f x)) = some 1 → m (.inl (f y)) = some 1 → False) →
      ∃ A : Option X, ∀ x, m (.inl (f x)) = some (if A = some x then 1 else 0) := by
    intro f range uniq
    by_cases ex : ∃ x, m (.inl (f x)) = some 1
    · obtain ⟨x, hx⟩ := ex
      refine ⟨some x, fun y => ?_⟩
      by_cases c : x = y
      · subst c; rw [if_pos rfl]; exact hx
      · rw [if_neg fun z => c (Option.some.inj z)]
        obtain ⟨z, hz⟩ := val (f y)
        have := range y z hz
        by_cases o : z = 1
        · rw [o] at hz; exact (uniq x y c hx hz).elim
        · have : z = 0 := by omega
          rw [hz, this]
    · refine ⟨none, fun y => ?_⟩
      rw [if_neg (by intro z; cases z)]
      obtain ⟨z, hz⟩ := val (f y)
      have := range y z hz
      by_cases o : z = 1
      · rw [o] at hz; exact absurd ⟨y, hz⟩ ex
      · have : z = 0 := by omega
        rw [hz, this]
  obtain ⟨A, hA⟩ := one .a (fun x z e => h.place _ z e) (by
    intro x y ne hx hy
    obtain ⟨i, n, b⟩ := h.rule (.uniqA x y)
    match i, n with
    | .inl (.a z), n =>
      have n : z = x ∨ z = y := n
      rcases n with rfl | rfl
      · exact b 1 hx ⟨ne, rfl⟩
      · exact b 1 hy ⟨ne, rfl⟩)
  obtain ⟨B, hB⟩ := one .b (fun x z e => h.place _ z e) (by
    intro x y ne hx hy
    obtain ⟨i, n, b⟩ := h.rule (.uniqB x y)
    match i, n with
    | .inl (.b z), n =>
      have n : z = x ∨ z = y := n
      rcases n with rfl | rfl
      · exact b 1 hx ⟨ne, rfl⟩
      · exact b 1 hy ⟨ne, rfl⟩)
  refine ⟨p, A, B, fun v => m (.inr v), ?_⟩
  funext i
  match i with
  | .inl .g => exact hp
  | .inl (.a x) => rw [hA x]; simp only [setting]
  | .inl (.b x) => rw [hB x]; simp only [setting]
  | .inr v => rfl

theorem legal_joint {m : Aux X ⊕ V → Option Int} (h : (rules P).Legal m) : (rules P).Joint m m :=
  ⟨h, h, fun r => (h.rule r).imp fun _ c => ⟨c, c⟩⟩

theorem nice_of_legal (h : (rules P).Legal (setting p A B w)) : Nice P p A B w := by
  have j := legal_joint h
  refine ⟨h.place (.inl .g) p rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases joint_first j with c | ⟨x, c, _⟩
    · exact .inl c.1
    · exact .inr ⟨x, c⟩
  · rcases joint_second j with c | ⟨x, c, _⟩
    · exact .inl c.1
    · exact .inr ⟨x, c⟩
  · exact fun x v a t => joint_fitA j (.inl a) (.inl t)
  · exact fun x v a t => joint_fitB j (.inl a) (.inl t)
  · exact fun x y o a b => joint_swing j (.inl o) (.inl a) (.inl b) fun v t => .inl t
  · intro v z e
    have : 2 ≤ z ∧ z ≤ 3 := h.place (.inr v) z e
    omega
  · exact fun v e => (joint_door j (.inl e)).1
  · exact fun v t e f => joint_two j (.inl e) (.inl f)
  · refine fun x v a e => joint_leave j ?_ (.inl e) (.inl a) fun t s => .inl (minus_iff.1 s).1
    cases c : minus (there w) v v with
    | false => rfl
    | true => exact absurd rfl (minus_iff.1 c).2

/-! ### The reading -/

open Classical in
noncomputable def pick (x0 : X) (Q : X → Prop) : X := if h : ∃ x, Q x then Classical.choose h else x0

omit [Listed V] in
theorem pick_one {x0 x : X} {Q : X → Prop} (h : ∀ y, Q y ↔ y = x) : pick x0 Q = x := by
  unfold pick
  have e : ∃ x, Q x := ⟨x, (h x).2 rfl⟩
  rw [dif_pos e]
  exact (h _).1 (Classical.choose_spec e)

open Classical in
/-- The position noted in the notebook that counts. -/
noncomputable def note (x0 : X) (m : Aux X ⊕ V → Option Int) : X :=
  if m (.inl .g) = some 2 then pick x0 fun x => m (.inl (.b x)) = some 1
  else pick x0 fun x => m (.inl (.a x)) = some 1

/-- The reading: the noted position without the parts that are gone. -/
noncomputable def read (P : Puzzle V X) (x0 : X) (m : Aux X ⊕ V → Option Int) : X :=
  P.rest (there fun v => m (.inr v)) (note x0 m)

theorem read_a {x0 x : X} (h : p ≠ 2) (a : A = some x) :
    read P x0 (setting p A B w) = P.rest (there w) x := by
  have e : note x0 (setting p A B w) = x := by
    unfold note
    rw [if_neg (show ¬ setting p A B w (.inl .g) = some 2 from fun z => h (Option.some.inj z))]
    refine pick_one fun y => setting_a.trans ?_
    rw [a]
    exact ⟨fun z => (Option.some.inj z).symm, fun z => by rw [z]⟩
  show P.rest (there w) (note x0 (setting p A B w)) = _
  rw [e]

theorem read_b {x0 x : X} (h : p = 2) (b : B = some x) :
    read P x0 (setting p A B w) = P.rest (there w) x := by
  have e : note x0 (setting p A B w) = x := by
    unfold note
    rw [if_pos (show setting p A B w (.inl .g) = some 2 from congrArg some h)]
    refine pick_one fun y => setting_b.trans ?_
    rw [b]
    exact ⟨fun z => (Option.some.inj z).symm, fun z => by rw [z]⟩
  show P.rest (there w) (note x0 (setting p A B w)) = _
  rw [e]

/-- A part rests, moves by one place, or passes between the door and gone. -/
def Hop (a b : Option Int) : Prop :=
  a = b ∨ (∃ z t, a = some z ∧ b = some t ∧ (t = z + 1 ∨ z = t + 1)) ∨
    (a = some 3 ∧ b = none) ∨ (a = none ∧ b = some 3)

theorem Hop.symm {a b : Option Int} (h : Hop a b) : Hop b a := by
  rcases h with h | ⟨z, t, a, b, c⟩ | h | h
  · exact .inl h.symm
  · exact .inr (.inl ⟨t, z, b, a, c.symm⟩)
  · exact .inr (.inr (.inr ⟨h.2, h.1⟩))
  · exact .inr (.inr (.inl ⟨h.2, h.1⟩))

theorem Joint.symm {I C : Type} {W : Written I C} {m n : I → Option Int} (h : W.Joint m n) :
    W.Joint n m := ⟨h.second, h.first, fun r => (h.both r).imp fun _ c => ⟨c.2, c.1⟩⟩

/-- A part goes out. -/
theorem sound_leave {x0 : X} (j : Both P p q A B A' B' w u)
    (hop : ∀ v, Hop (w v) (u v)) {v : V} (a : w v = some 3) (b : u v = none) :
    P.move (read P x0 (setting p A B w)) (read P x0 (setting q A' B' u)) := by
  obtain ⟨p0, q0⟩ := joint_door j (.inl a)
  have others : ∀ t, t ≠ v → there u t = there w t := by
    intro t ne
    rcases hop t with h | ⟨z, s, h, h', _⟩ | h | h
    · unfold there; rw [h]
    · unfold there; rw [h, h']; rfl
    · exact absurd (joint_two j (.inl h.1) (.inl a)) ne
    · exact absurd (joint_two j (.inr h.2) (.inl a)) ne
  have out : there u v = false := by unfold there; rw [b]; rfl
  rcases joint_first j with c | ⟨x, e, e'⟩
  · omega
  · rw [read_a (by omega) e, read_a (by omega) e']
    have l := joint_leave j (U := there u) out (.inl a) (.inl e) fun _ t => .inr t
    have same : plus (there u) v = there w := by
      funext t
      by_cases c : t = v
      · subst c
        rw [plus_iff.2 (.inr rfl), there_iff.2 ⟨_, a⟩]
      · rw [← others t c]
        cases d : there u t with
        | true => exact plus_iff.2 (.inl d)
        | false =>
          cases f : plus (there u) v t with
          | false => rfl
          | true =>
            rcases plus_iff.1 f with g | g
            · rw [d] at g; exact absurd g (by decide)
            · exact absurd g c
    unfold Leaves at l
    rwa [same] at l

/-- **Nothing wrong can happen.** -/
theorem sound (back : P.Reversible) {x0 : X} {m n : Aux X ⊕ V → Option Int} (j : (rules P).Joint m n)
    (hm : ∀ j, m (.inl j) ≠ none) (hn : ∀ j, n (.inl j) ≠ none) (hop : ∀ i, Hop (m i) (n i)) :
    read P x0 m = read P x0 n ∨ P.move (read P x0 m) (read P x0 n) := by
  obtain ⟨p, A, B, w, rfl⟩ := legal_setting j.first hm
  obtain ⟨q, A', B', u, rfl⟩ := legal_setting j.second hn
  have hv : ∀ v, Hop (w v) (u v) := fun v => hop (.inr v)
  by_cases c1 : ∃ v, w v = some 3 ∧ u v = none
  · obtain ⟨v, a, b⟩ := c1
    exact .inr (sound_leave j hv a b)
  by_cases c2 : ∃ v, u v = some 3 ∧ w v = none
  · obtain ⟨v, a, b⟩ := c2
    exact .inr (back (sound_leave (Joint.symm j) (fun v => (hv v).symm) a b))
  have same : there w = there u := by
    funext v
    unfold there
    rcases hv v with h | ⟨z, s, h, h', _⟩ | h | h
    · rw [h]
    · rw [h, h']; rfl
    · exact absurd ⟨v, h⟩ c1
    · exact absurd ⟨v, h.2, h.1⟩ c2
  have gp : 0 ≤ p ∧ p ≤ 2 := j.first.place (.inl .g) p rfl
  have gq : 0 ≤ q ∧ q ≤ 2 := j.second.place (.inl .g) q rfl
  have gh : p = q ∨ q = p + 1 ∨ p = q + 1 := by
    rcases hop (.inl .g) with h | ⟨z, s, h, h', o⟩ | h | h
    · exact .inl (Option.some.inj h)
    · have h := Option.some.inj h
      have h' := Option.some.inj h'
      omega
    · cases h.2
    · cases h.1
  by_cases cp : p = 2
  · rcases joint_second j with c | ⟨y, e, e'⟩
    · omega
    by_cases cq : q = 2
    · rw [read_b cp e, read_b cq e', same]; exact .inl rfl
    · rcases joint_first j with c | ⟨x, f, f'⟩
      · omega
      have g := joint_swing j (U := there w) (.inr (by omega)) (.inl f) (.inl e) fun _ t => .inl t
      rw [read_b cp e, read_a cq f', ← same]
      rcases g with g | g
      · exact .inl g.symm
      · exact .inr (back g)
  · rcases joint_first j with c | ⟨x, f, f'⟩
    · omega
    by_cases cq : q = 2
    · rcases joint_second j with c | ⟨y, e, e'⟩
      · omega
      have g := joint_swing j (U := there w) (.inl (by omega)) (.inl f) (.inl e) fun _ t => .inl t
      rw [read_a cp f, read_b cq e', ← same]
      exact g
    · rw [read_a cp f, read_a cq f', same]; exact .inl rfl

end TakeApart
namespace TakeApart

variable {V X : Type} [Listed V] {P : Puzzle V X} {p q : Int} {A B A' B' : Option X}
  {w u : V → Option Int} {x0 : X}

/-! ### Everything possible can be done -/

/-- One main part moves. -/
def Turn (P : Puzzle V X) (m n : Aux X ⊕ V → Option Int) : Prop :=
  (rules P).Legal m ∧ (rules P).Legal n ∧ ∃ i, Hop (m i) (n i) ∧ ∀ j, j ≠ i → n j = m j

/-- Play with the main parts. The number counts the changes of the reading. -/
inductive Main (P : Puzzle V X) (x0 : X) (m : Aux X ⊕ V → Option Int) :
    Nat → (Aux X ⊕ V → Option Int) → Prop
  | stay : (rules P).Legal m → Main P x0 m 0 m
  | quiet {k n o} : Main P x0 m k n → Turn P n o → read P x0 o = read P x0 n → Main P x0 m k o
  | count {k n o} : Main P x0 m k n → Turn P n o → read P x0 o ≠ read P x0 n → Main P x0 m (k + 1) o

theorem Turn.symm {m n : Aux X ⊕ V → Option Int} (h : Turn P m n) : Turn P n m := by
  obtain ⟨a, b, i, c, d⟩ := h
  exact ⟨b, a, i, c.symm, fun j z => (d j z).symm⟩

theorem Main.trans {k l : Nat} {m n o : Aux X ⊕ V → Option Int} (h : Main P x0 m k n)
    (g : Main P x0 n l o) : Main P x0 m (k + l) o := by
  induction g with
  | stay _ => exact h
  | quiet _ t e ih => exact .quiet ih t e
  | count _ t e ih => exact .count ih t e

theorem Main.symm {k : Nat} {m n : Aux X ⊕ V → Option Int} (h : Main P x0 m k n) :
    Main P x0 n k m := by
  induction h with
  | stay l => exact .stay l
  | @quiet k n o _ t e ih =>
    have := (Main.quiet (.stay t.2.1) t.symm e.symm).trans ih
    rwa [Nat.zero_add] at this
  | @count k n o _ t e ih =>
    have := (Main.count (.stay t.2.1) t.symm (Ne.symm e)).trans ih
    rwa [Nat.add_comm] at this

theorem turn_quiet (law : P.Lawful) (h : Nice P p A B w) (g : Nice P q A' B' u)
    (d : ∃ i, Hop (setting p A B w i) (setting q A' B' u i) ∧
      ∀ j, j ≠ i → setting q A' B' u j = setting p A B w j)
    (e : read P x0 (setting q A' B' u) = read P x0 (setting p A B w)) :
    Main P x0 (setting p A B w) 0 (setting q A' B' u) :=
  .quiet (.stay (h.legal law)) ⟨h.legal law, g.legal law, d⟩ e

omit [Listed V] in
theorem diff_g (o : q = p + 1 ∨ p = q + 1) : ∃ i : Aux X ⊕ V, Hop (setting p A B w i) (setting q A B w i) ∧
    ∀ j, j ≠ i → setting q A B w j = setting p A B w j := by
  refine ⟨.inl .g, .inr (.inl ⟨p, q, rfl, rfl, o⟩), ?_⟩
  intro j ne
  match j with
  | .inl .g => exact absurd rfl ne
  | .inl (.a x) => rfl
  | .inl (.b x) => rfl
  | .inr v => rfl

omit [Listed V] in
theorem diff_a (y : X) (o : (A = none ∧ A' = some y) ∨ (A = some y ∧ A' = none)) :
    ∃ i : Aux X ⊕ V, Hop (setting p A B w i) (setting p A' B w i) ∧
      ∀ j, j ≠ i → setting p A' B w j = setting p A B w j := by
  have on : setting p (some y) B w (.inl (.a y)) = some 1 := setting_a.2 rfl
  have off : ∀ x, setting p none B w (.inl (.a x)) = some 0 := fun x => by
    show some _ = _
    rw [if_neg (by intro z; cases z)]
  have other : ∀ x, x ≠ y → setting p (some y) B w (.inl (.a x)) = some 0 := fun x ne => by
    show some _ = _
    rw [if_neg fun z => ne (Option.some.inj z).symm]
  refine ⟨.inl (.a y), ?_, ?_⟩
  · rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨0, 1, off y, on, .inl rfl⟩)
    · exact .inr (.inl ⟨1, 0, on, off y, .inr rfl⟩)
  · intro j ne
    match j with
    | .inl .g => rfl
    | .inl (.a x) =>
      have ne : x ≠ y := fun z => ne (by rw [z])
      rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [off, other x ne]
      · rw [off, other x ne]
    | .inl (.b x) => rfl
    | .inr v => rfl

omit [Listed V] in
theorem diff_b (y : X) (o : (B = none ∧ B' = some y) ∨ (B = some y ∧ B' = none)) :
    ∃ i : Aux X ⊕ V, Hop (setting p A B w i) (setting p A B' w i) ∧
      ∀ j, j ≠ i → setting p A B' w j = setting p A B w j := by
  have on : setting p A (some y) w (.inl (.b y)) = some 1 := setting_b.2 rfl
  have off : ∀ x, setting p A none w (.inl (.b x)) = some 0 := fun x => by
    show some _ = _
    rw [if_neg (by intro z; cases z)]
  have other : ∀ x, x ≠ y → setting p A (some y) w (.inl (.b x)) = some 0 := fun x ne => by
    show some _ = _
    rw [if_neg fun z => ne (Option.some.inj z).symm]
  refine ⟨.inl (.b y), ?_, ?_⟩
  · rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨0, 1, off y, on, .inl rfl⟩)
    · exact .inr (.inl ⟨1, 0, on, off y, .inr rfl⟩)
  · intro j ne
    match j with
    | .inl .g => rfl
    | .inl (.b x) =>
      have ne : x ≠ y := fun z => ne (by rw [z])
      rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [off, other x ne]
      · rw [off, other x ne]
    | .inl (.a x) => rfl
    | .inr v => rfl

omit [Listed V] in
theorem diff_w (v : V) (o : Hop (w v) (u v)) (same : ∀ t, t ≠ v → u t = w t) :
    ∃ i : Aux X ⊕ V, Hop (setting p A B w i) (setting p A B u i) ∧
      ∀ j, j ≠ i → setting p A B u j = setting p A B w j := by
  refine ⟨.inr v, o, ?_⟩
  intro j ne
  match j with
  | .inl .g => rfl
  | .inl (.b x) => rfl
  | .inl (.a x) => rfl
  | .inr t => exact same t fun z => ne (by rw [z])

/-- The parts in `S` are at home and the others are gone. -/
def home (S : V → Bool) : V → Option Int := fun v => if S v then some 2 else none

omit [Listed V] in
theorem there_home (S : V → Bool) : there (home S) = S := by
  funext v
  unfold there home
  cases S v <;> rfl

omit [Listed V] in
theorem home_ne {S : V → Bool} {v : V} : home S v ≠ some 3 := by
  unfold home
  split
  · intro h; have := Option.some.inj h; omega
  · intro h; cases h

/-- All parts of `S` are still there in `x`. -/
def Covers (P : Puzzle V X) (S : V → Bool) (x : X) : Prop := ∀ v, S v = true → P.has x v

theorem nice_home {S : V → Bool} (range : 0 ≤ p ∧ p ≤ 2) (first : p = 2 ∨ ∃ x, A = some x)
    (second : p = 0 ∨ ∃ x, B = some x) (a : ∀ x, A = some x → Covers P S x)
    (b : ∀ x, B = some x → Covers P S x)
    (swing : ∀ x y, p = 1 → A = some x → B = some y → Good P S x y) : Nice P p A B (home S) where
  range := range
  first := first
  second := second
  fitA x v e t := a x e v (by rwa [there_home] at t)
  fitB x v e t := b x e v (by rwa [there_home] at t)
  swing x y o e f := by rw [there_home]; exact swing x y o e f
  stand v z e := by
    unfold home at e
    split at e
    · exact .inl (Option.some.inj e).symm
    · cases e
  door v e := absurd e home_ne
  two v t e := absurd e home_ne
  leave x v _ e := absurd e home_ne

/-- The resting setting: the parts in `S` at home, and the first notebook shows `y`. -/
noncomputable abbrev rest (S : V → Bool) (y : X) : Aux X ⊕ V → Option Int :=
  setting 0 (some y) none (home S)

theorem nice_rest {S : V → Bool} {y : X} (h : Covers P S y) : Nice P 0 (some y) none (home S) :=
  nice_home (by omega) (.inr ⟨_, rfl⟩) (.inl rfl) (fun x e => by cases e; exact h)
    (fun x e => by cases e) (fun _ _ e => by omega)

theorem read_rest {S : V → Bool} {y : X} : read P x0 (rest S y) = P.rest S y := by
  rw [read_a (by omega) rfl, there_home]

theorem calm_zero (law : P.Lawful) {S : V → Bool} {y : X} (h : Nice P 0 (some y) B (home S)) :
    Main P x0 (setting 0 (some y) B (home S)) 0 (rest S y) := by
  have c : Covers P S y := fun v t => h.fitA y v rfl (by rwa [there_home])
  cases B with
  | none => exact .stay (h.legal law)
  | some z =>
    exact turn_quiet law h (nice_rest c) (diff_b z (.inr ⟨rfl, rfl⟩))
      (by rw [read_a (by omega) rfl, read_a (by omega) rfl])

theorem calm_one (law : P.Lawful) {S : V → Bool} {y : X} (h : Nice P 1 (some y) B (home S)) :
    Main P x0 (setting 1 (some y) B (home S)) 0 (rest S y) := by
  have g : Nice P 0 (some y) B (home S) := nice_home (by omega) (.inr ⟨_, rfl⟩) (.inl rfl)
    (fun x e v t => h.fitA x v e (by rwa [there_home]))
    (fun x e v t => h.fitB x v e (by rwa [there_home])) (fun _ _ e => by omega)
  exact (turn_quiet law h g (diff_g (.inr rfl))
    (by rw [read_a (by omega) rfl, read_a (by omega) rfl])).trans (calm_zero law g)

theorem calm_two (law : P.Lawful) {S : V → Bool} {y : X} (h : Nice P 2 A (some y) (home S)) :
    Main P x0 (setting 2 A (some y) (home S)) 0 (rest S y) := by
  have c : Covers P S y := fun v t => h.fitB y v rfl (by rwa [there_home])
  have own : ∀ x, some y = some x → Covers P S x := fun x e => by cases e; exact c
  have n1 : Nice P 2 none (some y) (home S) := nice_home (by omega) (.inl rfl) (.inr ⟨_, rfl⟩)
    (fun x e => by cases e) own (fun _ _ e => by omega)
  have n2 : Nice P 2 (some y) (some y) (home S) := nice_home (by omega) (.inl rfl) (.inr ⟨_, rfl⟩)
    own own (fun _ _ e => by omega)
  have n3 : Nice P 1 (some y) (some y) (home S) := nice_home (by omega) (.inr ⟨_, rfl⟩)
    (.inr ⟨_, rfl⟩) own own (fun _ _ _ e f => by cases e; cases f; exact .inl rfl)
  have s1 : Main P x0 (setting 2 A (some y) (home S)) 0 (setting 2 none (some y) (home S)) := by
    cases A with
    | none => exact .stay (h.legal law)
    | some z =>
      exact turn_quiet law h n1 (diff_a z (.inr ⟨rfl, rfl⟩)) (by rw [read_b rfl rfl, read_b rfl rfl])
  have s2 : Main P x0 (setting 2 none (some y) (home S)) 0 (setting 2 (some y) (some y) (home S)) :=
    turn_quiet law n1 n2 (diff_a y (.inl ⟨rfl, rfl⟩)) (by rw [read_b rfl rfl, read_b rfl rfl])
  have s3 : Main P x0 (setting 2 (some y) (some y) (home S)) 0
      (setting 1 (some y) (some y) (home S)) :=
    turn_quiet law n2 n3 (diff_g (.inr rfl)) (by rw [read_b rfl rfl, read_a (by omega) rfl])
  exact ((s1.trans s2).trans s3).trans (calm_one law n3)

/-- Every setting can be brought to rest without a change of the reading. -/
theorem calm (law : P.Lawful) (h : Nice P p A B w) :
    ∃ y, Covers P (there w) y ∧ Main P x0 (setting p A B w) 0 (rest (there w) y) := by
  have inside : ∀ {p A B}, Nice P p A B (home (there w)) →
      ∃ y, Covers P (there w) y ∧ Main P x0 (setting p A B (home (there w))) 0 (rest (there w) y) := by
    intro p A B h
    have r := h.range
    have cases_ : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases cases_ with rfl | rfl | rfl
    · rcases h.first with c | ⟨y, rfl⟩
      · omega
      · exact ⟨y, fun v t => h.fitA y v rfl (by rwa [there_home]), calm_zero law h⟩
    · rcases h.first with c | ⟨y, rfl⟩
      · omega
      · exact ⟨y, fun v t => h.fitA y v rfl (by rwa [there_home]), calm_one law h⟩
    · rcases h.second with c | ⟨y, rfl⟩
      · omega
      · exact ⟨y, fun v t => h.fitB y v rfl (by rwa [there_home]), calm_two law h⟩
  have h' : Nice P p A B (home (there w)) := nice_home h.range h.first h.second
    (fun x e v t => h.fitA x v e t) (fun x e v t => h.fitB x v e t) h.swing
  by_cases d : ∃ v, w v = some 3
  · obtain ⟨v, hv⟩ := d
    have same : ∀ t, t ≠ v → home (there w) t = w t := by
      intro t ne
      cases e : w t with
      | none =>
        have : there w t = false := by unfold there; rw [e]; rfl
        unfold home; rw [this]; rfl
      | some z =>
        have a : there w t = true := there_iff.2 ⟨z, e⟩
        have : z = 2 := by
          rcases h.stand t z e with c | c
          · exact c
          · rw [c] at e; exact absurd (h.two t v e hv) ne
        unfold home; rw [a, this]; rfl
    have at_ : home (there w) v = some 2 := by
      have a : there w v = true := there_iff.2 ⟨3, hv⟩
      unfold home; rw [a]; rfl
    have zero := h.door v hv
    subst zero
    obtain ⟨y, c, m⟩ := inside h'
    refine ⟨y, c, (turn_quiet law h h' (diff_w v ?_ same) ?_).trans m⟩
    · exact .inr (.inl ⟨3, 2, hv, at_, .inr rfl⟩)
    · rcases h.first with c | ⟨x, c⟩
      · omega
      · rw [read_a (by omega) c, read_a (by omega) c, there_home]
  · have same : home (there w) = w := by
      funext t
      cases e : w t with
      | none =>
        have : there w t = false := by unfold there; rw [e]; rfl
        unfold home; rw [this]; rfl
      | some z =>
        have a : there w t = true := there_iff.2 ⟨z, e⟩
        have : z = 2 := by
          rcases h.stand t z e with c | c
          · exact c
          · rw [c] at e; exact absurd ⟨t, e⟩ d
        unfold home; rw [a, this]; rfl
    have := inside h'
    rwa [same] at this

/-- From one noted position to another. -/
theorem swing_over (law : P.Lawful) {S : V → Bool} {y z : X} (cy : Covers P S y) (cz : Covers P S z)
    (good : Good P S y z) : (P.rest S y = P.rest S z → Main P x0 (rest S y) 0 (rest S z)) ∧
      (P.rest S y ≠ P.rest S z → Main P x0 (rest S y) 1 (rest S z)) := by
  have a : ∀ x, some y = some x → Covers P S x := fun x e => by cases e; exact cy
  have b : ∀ x, some z = some x → Covers P S x := fun x e => by cases e; exact cz
  have n0 := nice_rest cy
  have n1 : Nice P 0 (some y) (some z) (home S) := nice_home (by omega) (.inr ⟨_, rfl⟩) (.inl rfl)
    a b (fun _ _ e => by omega)
  have n2 : Nice P 1 (some y) (some z) (home S) := nice_home (by omega) (.inr ⟨_, rfl⟩)
    (.inr ⟨_, rfl⟩) a b (fun _ _ _ e f => by cases e; cases f; exact good)
  have n3 : Nice P 2 (some y) (some z) (home S) := nice_home (by omega) (.inl rfl)
    (.inr ⟨_, rfl⟩) a b (fun _ _ e => by omega)
  have s1 : Main P x0 (rest S y) 0 (setting 0 (some y) (some z) (home S)) :=
    turn_quiet law n0 n1 (diff_b z (.inl ⟨rfl, rfl⟩))
      (by rw [read_a (by omega) rfl, read_a (by omega) rfl])
  have s2 : Main P x0 (setting 0 (some y) (some z) (home S)) 0
      (setting 1 (some y) (some z) (home S)) :=
    turn_quiet law n1 n2 (diff_g (.inl rfl)) (by rw [read_a (by omega) rfl, read_a (by omega) rfl])
  have t : Turn P (setting 1 (some y) (some z) (home S)) (setting 2 (some y) (some z) (home S)) :=
    ⟨n2.legal law, n3.legal law, diff_g (.inl rfl)⟩
  have r1 : read P x0 (setting 1 (some y) (some z) (home S)) = P.rest S y := by
    rw [read_a (by omega) rfl, there_home]
  have r2 : read P x0 (setting 2 (some y) (some z) (home S)) = P.rest S z := by
    rw [read_b rfl rfl, there_home]
  have last := calm_two (x0 := x0) law n3
  constructor
  · intro e
    exact (Main.quiet (s1.trans s2) t (by rw [r1, r2, e])).trans last
  · intro e
    exact (Main.count (s1.trans s2) t (by rw [r1, r2]; exact Ne.symm e)).trans last

open Classical in
/-- A part goes to the door and out. -/
theorem go_out (law : P.Lawful) {S : V → Bool} {y : X} {v : V} (cy : Covers P S y) (hv : S v = true)
    (ok : P.move (P.rest S y) (P.rest (minus S v) y)) :
    Main P x0 (rest S y) 1 (rest (minus S v) y) := by
  let u : V → Option Int := fun t => if t = v then some 3 else home S t
  have uv : u v = some 3 := if_pos rfl
  have ut : ∀ t, t ≠ v → u t = home S t := fun t ne => if_neg ne
  have tu : there u = S := by
    funext t
    by_cases c : t = v
    · subst c; rw [hv]; exact there_iff.2 ⟨3, uv⟩
    · have : there u t = there (home S) t := by unfold there; rw [ut t c]
      rw [this, there_home]
  have only : ∀ t, u t = some 3 → t = v := fun t e => by
    apply Classical.byContradiction
    intro c
    rw [ut t c] at e
    exact home_ne e
  have n0 := nice_rest cy
  have n1 : Nice P 0 (some y) none u := by
    refine ⟨by omega, .inr ⟨_, rfl⟩, .inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t e h; cases e; rw [tu] at h; exact cy t h
    · intro x t e; cases e
    · intro _ _ e; omega
    · intro t z e
      by_cases c : t = v
      · subst c; rw [uv] at e; exact .inr (Option.some.inj e).symm
      · rw [ut t c] at e; exact n0.stand t z e
    · intro _ _; rfl
    · intro t s e f; rw [only t e, only s f]
    · intro x t e f
      cases e
      have := only t f
      subst this
      have same : plus (minus (there u) t) t = S := by
        rw [tu]
        funext s
        cases c : S s with
        | true => exact plus_iff.2 (by
            by_cases d : s = t
            · exact .inr d
            · exact .inl (minus_iff.2 ⟨c, d⟩))
        | false =>
          cases d : plus (minus S t) t s with
          | false => rfl
          | true =>
            rcases plus_iff.1 d with e | e
            · rw [(minus_iff.1 e).1] at c; exact absurd c (by decide)
            · rw [e, hv] at c; exact absurd c (by decide)
      unfold Leaves
      rw [same, tu]
      exact ok
  have n2 : Nice P 0 (some y) none (home (minus S v)) := nice_rest fun t h => cy t (minus_iff.1 h).1
  have s1 : Main P x0 (rest S y) 0 (setting 0 (some y) none u) := by
    refine turn_quiet law n0 n1 (diff_w v ?_ ut) ?_
    · refine .inr (.inl ⟨2, 3, ?_, uv, .inl rfl⟩)
      unfold home; rw [hv]; rfl
    · rw [read_a (by omega) rfl, read_a (by omega) rfl, tu, there_home]
  refine Main.count s1 ⟨n1.legal law, n2.legal law, diff_w v ?_ ?_⟩ ?_
  · refine .inr (.inr (.inl ⟨uv, ?_⟩))
    have : minus S v v = false := by
      cases c : minus S v v with
      | false => rfl
      | true => exact absurd rfl (minus_iff.1 c).2
    unfold home; rw [this]; rfl
  · intro t ne
    rw [ut t ne]
    have : minus S v t = S t := by
      cases c : S t with
      | true => exact minus_iff.2 ⟨c, ne⟩
      | false =>
        cases d : minus S v t with
        | false => rfl
        | true => rw [(minus_iff.1 d).1] at c; exact absurd c (by decide)
    unfold home; rw [this]
  · rw [read_a (by omega) rfl, read_a (by omega) rfl, tu, there_home]
    intro e
    rw [e] at ok
    exact P.moves ok

open Classical in
/-- The set of parts that are still there in `x`. -/
noncomputable def left (P : Puzzle V X) (x : X) : V → Bool := fun v => decide (P.has x v)

omit [Listed V] in
theorem left_iff {x : X} {v : V} : left P x v = true ↔ P.has x v := by simp [left]

omit [Listed V] in
theorem covers_left (x : X) : Covers P (left P x) x := fun _ h => left_iff.1 h

theorem rest_left (x : X) : P.rest (left P x) x = x := rest_self fun _ h => left_iff.2 h

theorem left_rest {S : V → Bool} {y : X} (c : Covers P S y) : left P (P.rest S y) = S := by
  funext v
  cases e : S v with
  | true => exact left_iff.2 (has_rest.2 ⟨c v e, e⟩)
  | false =>
    cases d : left P (P.rest S y) v with
    | false => rfl
    | true => rw [(has_rest.1 (left_iff.1 d)).2] at e; exact absurd e (by decide)

/-- The resting setting of a position. -/
noncomputable def sit (P : Puzzle V X) (x : X) : Aux X ⊕ V → Option Int := rest (left P x) x

theorem read_sit (x : X) : read P x0 (sit P x) = x := read_rest.trans (rest_left x)

theorem sit_legal (law : P.Lawful) (x : X) : (rules P).Legal (sit P x) :=
  (nice_rest (covers_left x)).legal law

theorem one_move (law : P.Lawful) (back : P.Reversible) (single : P.OneByOne) {x y : X}
    (h : P.move x y) : Main P x0 (sit P x) 1 (sit P y) := by
  have out : ∀ {x y v}, P.move x y → P.has x v → y = P.away v x →
      Main P x0 (sit P x) 1 (sit P y) := by
    intro x y v h hv e
    have same : left P y = minus (left P x) v := by
      funext t
      rw [e]
      cases c : minus (left P x) v t with
      | true =>
        have := minus_iff.1 c
        exact left_iff.2 (P.has_away.2 ⟨left_iff.1 this.1, this.2⟩)
      | false =>
        cases d : left P (P.away v x) t with
        | false => rfl
        | true =>
          have := P.has_away.1 (left_iff.1 d)
          rw [minus_iff.2 ⟨left_iff.2 this.1, this.2⟩] at c
          exact absurd c (by decide)
    have r : P.rest (minus (left P x) v) x = y := by
      have a : P.away v (P.rest (left P x) x) = P.rest (minus (left P x) v) x :=
        away_rest fun t => minus_iff
      rw [← a, rest_left, e]
    have c' : Covers P (minus (left P x) v) x := fun t z => covers_left x t (minus_iff.1 z).1
    have s1 := go_out (x0 := x0) law (covers_left x) (left_iff.2 hv) (by rw [rest_left, r]; exact h)
    have cy : Covers P (minus (left P x) v) y := by rw [← same]; exact covers_left y
    have s2 := (swing_over (x0 := x0) law c' cy
      (.inl (by rw [r, ← same, rest_left]))).1 (by rw [r, ← same, rest_left])
    have := s1.trans s2
    unfold sit
    rw [same]
    exact this
  rcases single h with c | ⟨v, c | c⟩
  · have same : left P x = left P y := by
      funext v
      cases d : left P y v with
      | true => exact left_iff.2 ((c v).2 (left_iff.1 d))
      | false =>
        cases e : left P x v with
        | false => rfl
        | true => rw [left_iff.2 ((c v).1 (left_iff.1 e))] at d; exact absurd d (by decide)
    have cx : Covers P (left P y) x := same ▸ covers_left x
    have rx : P.rest (left P y) x = x := same ▸ rest_left x
    have := (swing_over (x0 := x0) law cx (covers_left y)
      (by unfold Good; rw [rx, rest_left]; exact .inr h)).2
      (by rw [rx, rest_left]; intro e; rw [e] at h; exact P.moves h)
    unfold sit
    rw [same]
    exact this
  · exact out h c.1 c.2
  · exact (out (back h) c.1 c.2).symm

/-- Every solution can be played. -/
theorem walk_main (law : P.Lawful) (back : P.Reversible) (single : P.OneByOne) {x y : X} {k : Nat}
    (h : P.Walk x k y) : Main P x0 (sit P x) k (sit P y) := by
  induction h with
  | stay => exact .stay (sit_legal law x)
  | move _ m ih => exact ih.trans (one_move law back single m)

theorem to_sit (law : P.Lawful) {m : Aux X ⊕ V → Option Int} (h : (rules P).Legal m)
    (here : ∀ j, m (.inl j) ≠ none) : Main P x0 m 0 (sit P (read P x0 m)) := by
  obtain ⟨p, A, B, w, rfl⟩ := legal_setting h here
  obtain ⟨y, c, r⟩ := calm (x0 := x0) law (nice_of_legal h)
  have same : read P x0 (setting p A B w) = P.rest (there w) y := by
    have : ∀ {k m n}, Main P x0 m k n → k = 0 → read P x0 n = read P x0 m := by
      intro k m n h
      induction h with
      | stay _ => exact fun _ => rfl
      | quiet _ _ e ih => exact fun z => e.trans (ih z)
      | count _ _ _ _ => exact fun z => absurd z (by omega)
    rw [← this r rfl, read_rest]
  rw [same]
  have l := left_rest c
  have c' : Covers P (there w) (P.rest (there w) y) := by
    intro v t
    exact has_rest.2 ⟨c v t, t⟩
  have e : P.rest (there w) y = P.rest (there w) (P.rest (there w) y) :=
    (rest_rest fun _ z => z).symm
  have := r.trans ((swing_over (x0 := x0) law c c' (.inl e)).1 e)
  unfold sit
  rw [l]
  exact this

end TakeApart
namespace TakeApart

/-! ### Boxes from which parts can be taken -/

open Classical in
/-- The arrangement `s` with part `p` taken out. -/
noncomputable def drop {Q D : Type} (p : Q) (s : Q → Option D) : Q → Option D :=
  fun q => if q = p then none else s q

/-- A box of any kind with a visible part for every `v`. An arrangement gives every part its place, or
`none` when the part is gone. The law `check` is for the moment of a step, when a part may just have
come out. Nothing else is asked than that taking a visible part out disturbs nothing. -/
structure OpenBox (V : Type) where
  Part : Type
  Place : Type
  shown : V → Part
  legal : (Part → Option Place) → Prop
  check : (Part → Option Place) → Prop
  away : Part → Place → Prop
  legal_here : ∀ {s p d}, legal s → s p = some d → ¬ away p d
  Way : Type
  go : Way → Place → Place
  legal_drop : ∀ {s} v, legal s → legal (drop (shown v) s)
  check_drop : ∀ {s} v, check s → check (drop (shown v) s)

/-- A legal arrangement in which no hidden part is missing. -/
def OpenBox.Full {V : Type} (B : OpenBox V) (s : B.Part → Option B.Place) : Prop :=
  B.legal s ∧ ∀ p, (∀ v, B.shown v ≠ p) → s p ≠ none

/-- One step or its reverse. A group of parts moves together, and the parts that are then away are
put aside. If `one` holds, the group is a single part. -/
def OpenBox.Link {V : Type} (B : OpenBox V) (one : Prop) (s t : B.Part → Option B.Place) : Prop :=
  ∃ (w : B.Way) (G : B.Part → Prop), (one → ∃ p, ∀ q, G q ↔ q = p) ∧
    (PairSolids.Step B.check B.away (B.go w) G s t ∨ PairSolids.Step B.check B.away (B.go w) G t s)

/-- Playing with the box. The number counts how often the reading changes. -/
inductive OpenBox.Play {V X : Type} (B : OpenBox V) (reading : (B.Part → Option B.Place) → X)
    (one : Prop) (s : B.Part → Option B.Place) : Nat → (B.Part → Option B.Place) → Prop
  | stay : B.Full s → OpenBox.Play B reading one s 0 s
  | quiet {k t u} : OpenBox.Play B reading one s k t → B.Link one t u → B.Full u →
      reading u = reading t → OpenBox.Play B reading one s k u
  | count {k t u} : OpenBox.Play B reading one s k t → B.Link one t u → B.Full u →
      reading u ≠ reading t → OpenBox.Play B reading one s (k + 1) u

/-- The box is the puzzle. -/
structure OpenBox.Is {V X : Type} (B : OpenBox V) (P : Puzzle V X)
    (reading : (B.Part → Option B.Place) → X) (one : Prop) : Prop where
  /-- every position can be shown -/
  all : ∀ x, ∃ s, B.Full s ∧ reading s = x
  /-- the reading shows which parts are still in the box -/
  there : ∀ s, B.Full s → ∀ v, P.has (reading s) v ↔ s (B.shown v) ≠ none
  /-- taking a part out of an arrangement sends it away in the reading -/
  taken : ∀ s, B.Full s → ∀ v, reading (drop (B.shown v) s) = P.away v (reading s)
  /-- plays and solutions have the same lengths, from every arrangement to every arrangement -/
  plays : ∀ k s t, B.Full s → B.Full t → (B.Play reading one s k t ↔ P.Walk (reading s) k (reading t))

section Necessary

variable {V X : Type} {B : OpenBox V} {P : Puzzle V X} {reading : (B.Part → Option B.Place) → X}
  {one : Prop}

theorem drop_same {Q D : Type} (p : Q) (s : Q → Option D) : drop p s p = none := if_pos rfl

theorem drop_other {Q D : Type} {p q : Q} (s : Q → Option D) (h : q ≠ p) : drop p s q = s q := if_neg h

/-- A step stays a step when a part is taken out everywhere, or nothing happens any more. -/
theorem step_drop {Q D : Type} {check : (Q → Option D) → Prop} {away : Q → D → Prop} {go : D → D}
    {G : Q → Prop} {s t : Q → Option D} (p : Q) (closed : ∀ s, check s → check (drop p s))
    (here : ∀ q d, s q = some d → ¬ away q d) (h : PairSolids.Step check away go G s t) :
    PairSolids.Step check away go (fun q => G q ∧ q ≠ p) (drop p s) (drop p t) ∨
      drop p s = drop p t := by
  obtain ⟨_, u, move, rest, ok, put⟩ := h
  by_cases any : ∃ q, G q ∧ q ≠ p
  · refine .inl ⟨any, drop p u, ?_, ?_, closed u ok, fun q => ?_⟩
    · intro q hq
      rw [drop_other _ hq.2, drop_other _ hq.2]
      exact move q hq.1
    · intro q hq
      by_cases c : q = p
      · rw [c, drop_same, drop_same]
      · rw [drop_other _ c, drop_other _ c]
        exact rest q fun g => hq ⟨g, c⟩
    · by_cases c : q = p
      · rw [c, drop_same, drop_same]
        exact ⟨fun a e => (by cases e), fun _ => rfl⟩
      · rw [drop_other _ c, drop_other _ c]
        exact put q
  · refine .inr (funext fun q => ?_)
    by_cases c : q = p
    · rw [c, drop_same, drop_same]
    · rw [drop_other _ c, drop_other _ c]
      have r := rest q fun g => any ⟨q, g, c⟩
      rw [(put q).2 fun a e => here q a (r ▸ e), r]

theorem full_drop {s : B.Part → Option B.Place} (v : V) (h : B.Full s) :
    B.Full (drop (B.shown v) s) :=
  ⟨B.legal_drop v h.1, fun p hp => by rw [drop_other _ (Ne.symm (hp v))]; exact h.2 p hp⟩

theorem link_symm {s t : B.Part → Option B.Place} (h : B.Link one s t) : B.Link one t s := by
  obtain ⟨w, G, a, b⟩ := h
  exact ⟨w, G, a, b.symm⟩

theorem link_drop {s t : B.Part → Option B.Place} (v : V) (hs : B.Full s) (ht : B.Full t)
    (h : B.Link one s t) : B.Link one (drop (B.shown v) s) (drop (B.shown v) t) ∨
      drop (B.shown v) s = drop (B.shown v) t := by
  have single : ∀ {G : B.Part → Prop}, (one → ∃ p, ∀ q, G q ↔ q = p) →
      (∃ q, G q ∧ q ≠ B.shown v) → one → ∃ p, ∀ q, (G q ∧ q ≠ B.shown v) ↔ q = p := by
    intro G a ⟨r, hr, ne⟩ o
    obtain ⟨p, hp⟩ := a o
    have : r = p := (hp r).1 hr
    subst this
    exact ⟨r, fun q => ⟨fun z => (hp q).1 z.1, fun z => by subst z; exact ⟨hr, ne⟩⟩⟩
  obtain ⟨w, G, a, h | h⟩ := h
  · rcases step_drop (away := B.away) (B.shown v) (fun _ c => B.check_drop v c)
      (fun q d e => B.legal_here hs.1 e) h with g | g
    · exact .inl ⟨w, _, single a g.1, .inl g⟩
    · exact .inr g
  · rcases step_drop (away := B.away) (B.shown v) (fun _ c => B.check_drop v c)
      (fun q d e => B.legal_here ht.1 e) h with g | g
    · exact .inl ⟨w, _, single a g.1, .inr g⟩
    · exact .inr g.symm

theorem OpenBox.Play.full {k : Nat} {s t : B.Part → Option B.Place} (h : B.Play reading one s k t) :
    B.Full s ∧ B.Full t := by
  induction h with
  | stay f => exact ⟨f, f⟩
  | quiet _ _ f _ ih => exact ⟨ih.1, f⟩
  | count _ _ f _ ih => exact ⟨ih.1, f⟩

theorem OpenBox.Play.trans {k l : Nat} {s t u : B.Part → Option B.Place} (h : B.Play reading one s k t)
    (g : B.Play reading one t l u) : B.Play reading one s (k + l) u := by
  induction g with
  | stay _ => exact h
  | quiet _ a b c ih => exact .quiet ih a b c
  | count _ a b c ih => exact .count ih a b c

theorem OpenBox.Play.symm {k : Nat} {s t : B.Part → Option B.Place} (h : B.Play reading one s k t) :
    B.Play reading one t k s := by
  induction h with
  | stay f => exact .stay f
  | @quiet k t u g a b c ih =>
    have := OpenBox.Play.trans (.quiet (.stay b) (link_symm a) g.full.2 c.symm) ih
    rwa [Nat.zero_add] at this
  | @count k t u g a b c ih =>
    have := OpenBox.Play.trans (.count (.stay b) (link_symm a) g.full.2 (Ne.symm c)) ih
    rwa [Nat.add_comm] at this

theorem walk_zero {x y : X} (h : P.Walk x 0 y) : x = y := by
  cases h; rfl

theorem walk_one {x y : X} : P.Walk x 1 y ↔ P.move x y := by
  constructor
  · intro h
    cases h with
    | move a b => cases a; exact b
  · exact fun h => .move .stay h

/-- A box that takes groups or single parts is a puzzle whose moves can be reversed. -/
theorem reversible_of_box (h : B.Is P reading one) : P.Reversible := by
  intro x y m
  obtain ⟨s, fs, rfl⟩ := h.all x
  obtain ⟨t, ft, rfl⟩ := h.all y
  exact walk_one.1 ((h.plays 1 t s ft fs).1 (OpenBox.Play.symm ((h.plays 1 s t fs ft).2 (walk_one.2 m))))

/-- Taking a part out of a whole play. -/
theorem play_drop (h : B.Is P reading one) (v : V) {k : Nat} {s t : B.Part → Option B.Place}
    (g : B.Play reading one s k t) : ∃ l, l ≤ k ∧
      B.Play reading one (drop (B.shown v) s) l (drop (B.shown v) t) := by
  induction g with
  | stay f => exact ⟨0, Nat.le_refl _, .stay (full_drop v f)⟩
  | @quiet k t u g a b c ih =>
    obtain ⟨l, le, q⟩ := ih
    refine ⟨l, le, ?_⟩
    rcases link_drop v g.full.2 b a with d | d
    · exact .quiet q d (full_drop v b) (by rw [h.taken u b, h.taken t g.full.2, c])
    · exact d ▸ q
  | @count k t u g a b _ ih =>
    obtain ⟨l, le, q⟩ := ih
    rcases link_drop v g.full.2 b a with d | d
    · by_cases e : reading (drop (B.shown v) u) = reading (drop (B.shown v) t)
      · exact ⟨l, by omega, .quiet q d (full_drop v b) e⟩
      · exact ⟨l + 1, by omega, .count q d (full_drop v b) e⟩
    · exact ⟨l, by omega, d ▸ q⟩

/-- **The law of removal is necessary**, also when groups of parts move. -/
theorem lawful_of_box (h : B.Is P reading one) : P.Lawful := by
  intro x y v m
  obtain ⟨s, fs, rfl⟩ := h.all x
  obtain ⟨t, ft, rfl⟩ := h.all y
  obtain ⟨l, le, q⟩ := play_drop h v ((h.plays 1 s t fs ft).2 (walk_one.2 m))
  have w := (h.plays l _ _ (full_drop v fs) (full_drop v ft)).1 q
  rw [h.taken s fs, h.taken t ft] at w
  have : l = 0 ∨ l = 1 := by omega
  rcases this with rfl | rfl
  · exact .inl (walk_zero w)
  · exact .inr (walk_one.1 w)

/-- A step that moves one part either keeps all parts in the box or takes out just this part. -/
theorem step_single {Q D : Type} {check : (Q → Option D) → Prop} {away : Q → D → Prop} {go : D → D}
    {G : Q → Prop} {s t : Q → Option D} (here : ∀ q d, s q = some d → ¬ away q d)
    (one : ∃ p, ∀ q, G q ↔ q = p) (h : PairSolids.Step check away go G s t) :
    (∀ q, s q = none ↔ t q = none) ∨ ∃ p, s p ≠ none ∧ t = drop p s := by
  obtain ⟨p, hp⟩ := one
  obtain ⟨_, u, move, rest, _, put⟩ := h
  have others : ∀ q, q ≠ p → t q = s q := fun q c => by
    have r := rest q fun g => c ((hp q).1 g)
    rw [(put q).2 fun a e => here q a (r ▸ e), r]
  obtain ⟨a, sa, ua⟩ := move p ((hp p).2 rfl)
  by_cases o : away p (go a)
  · refine .inr ⟨p, (by rw [sa]; intro z; cases z), funext fun q => ?_⟩
    by_cases c : q = p
    · rw [c, drop_same]; exact (put p).1 _ ua o
    · rw [drop_other _ c, others q c]
  · refine .inl fun q => ?_
    by_cases c : q = p
    · have : t p = some (go a) := by
        rw [(put p).2 fun b e => ?_, ua]
        rw [ua] at e
        cases e
        exact o
      rw [c, sa, this]
      exact ⟨fun z => (by cases z), fun z => (by cases z)⟩
    · rw [others q c]

/-- If one part moves at a time, then the moves of the puzzle take parts away one at a time. -/
theorem single_of_box (h : B.Is P reading one) (o : one) : P.OneByOne := by
  have side : ∀ {s t w G}, B.Full s → B.Full t → (∃ p, ∀ q, G q ↔ q = p) →
      PairSolids.Step B.check B.away (B.go w) G s t →
      (∀ v, P.has (reading s) v ↔ P.has (reading t) v) ∨
        ∃ v, P.has (reading s) v ∧ reading t = P.away v (reading s) := by
    intro s t w G fs ft a g
    rcases step_single (away := B.away) (fun q d e => B.legal_here fs.1 e) a g with c | ⟨p, c, d⟩
    · exact .inl fun v => by rw [h.there s fs, h.there t ft]; exact not_congr (c _)
    · by_cases e : ∃ v, B.shown v = p
      · obtain ⟨v, rfl⟩ := e
        exact .inr ⟨v, (h.there s fs v).2 c, by rw [d, h.taken s fs]⟩
      · exact absurd (by rw [d, drop_same]) (ft.2 p fun v z => e ⟨v, z⟩)
  have play : ∀ {k s t}, B.Play reading one s k t → (k = 0 → reading s = reading t) ∧
      (k = 1 → (∀ v, P.has (reading s) v ↔ P.has (reading t) v) ∨
        ∃ v, (P.has (reading s) v ∧ reading t = P.away v (reading s)) ∨
          (P.has (reading t) v ∧ reading s = P.away v (reading t))) := by
    intro k s t g
    induction g with
    | stay _ => exact ⟨fun _ => rfl, fun z => absurd z (by omega)⟩
    | quiet _ _ _ c ih => rw [c]; exact ih
    | @count k t u g a b _ ih =>
      refine ⟨fun z => absurd z (by omega), fun z => ?_⟩
      rw [ih.1 (by omega)]
      obtain ⟨w, G, d, e | e⟩ := a
      · rcases side g.full.2 b (d o) e with f | ⟨v, f⟩
        · exact .inl f
        · exact .inr ⟨v, .inl f⟩
      · rcases side b g.full.2 (d o) e with f | ⟨v, f⟩
        · exact .inl fun v => (f v).symm
        · exact .inr ⟨v, .inr f⟩
  intro x y m
  obtain ⟨s, fs, rfl⟩ := h.all x
  obtain ⟨t, ft, rfl⟩ := h.all y
  exact (play ((h.plays 1 s t fs ft).2 (walk_one.2 m))).2 rfl

end Necessary

end TakeApart
namespace TakeApart

open PairSolids (Spot Rules Part)

/-! ### Lists and numbers -/

/-- The numbers below `n`. -/
def numbers : (n : Nat) → Listed (Fin n)
  | 0 => ⟨[], fun i => i.elim0⟩
  | n + 1 => ⟨0 :: (numbers n).all.map Fin.succ, fun i => by
      refine Fin.cases (List.mem_cons_self _ _) (fun i => ?_) i
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ ((numbers n).complete i))⟩

instance (n : Nat) : Listed (Fin n) := numbers n

instance : Listed Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

section ListedOnes

variable {V X C : Type}

instance [Listed V] [Listed X] : Listed (V ⊕ X) where
  all := Listed.all.map .inl ++ Listed.all.map .inr
  complete a := by
    rw [List.mem_append]
    cases a with
    | inl a => exact .inl (List.mem_map_of_mem _ (Listed.complete a))
    | inr a => exact .inr (List.mem_map_of_mem _ (Listed.complete a))

instance [Listed V] [Listed X] : Listed (V × X) where
  all := Listed.all.bind fun a => Listed.all.map fun b => (a, b)
  complete a := by
    rw [List.mem_bind]
    exact ⟨a.1, Listed.complete _, List.mem_map.2 ⟨a.2, Listed.complete _, rfl⟩⟩

/-- A list of values gives a list for the image. -/
def Listed.onto [Listed V] (f : V → X) (h : ∀ x, ∃ v, f v = x) : Listed X where
  all := Listed.all.map f
  complete x := by
    obtain ⟨v, rfl⟩ := h x
    exact List.mem_map_of_mem _ (Listed.complete v)

/-- All sets of numbers below `n`. -/
def subsets : (n : Nat) → Listed (Fin n → Bool)
  | 0 => ⟨[fun _ => false], fun f => by
      have : f = fun _ => false := funext fun i => i.elim0
      rw [this]; exact List.mem_singleton.2 rfl⟩
  | n + 1 => by
      haveI := subsets n
      refine Listed.onto (V := Bool × (Fin n → Bool)) (fun a i => Fin.cases a.1 a.2 i) fun f => ?_
      refine ⟨(f 0, fun i => f i.succ), funext fun i => ?_⟩
      exact Fin.cases rfl (fun i => rfl) i

instance (n : Nat) : Listed (Fin n → Bool) := subsets n

instance [Listed X] : Listed (Aux X) :=
  Listed.onto (V := Bool ⊕ (X ⊕ X)) (fun | .inl _ => .g | .inr (.inl x) => .a x | .inr (.inr x) => .b x)
    fun | .g => ⟨.inl true, rfl⟩ | .a x => ⟨.inr (.inl x), rfl⟩ | .b x => ⟨.inr (.inr x), rfl⟩

instance [Listed V] [Listed X] [Listed (V → Bool)] : Listed (Clause V X) :=
  Listed.onto
    (V := Bool ⊕ ((Bool × X × X) ⊕ ((Bool × X × V) ⊕ ((X × X × (V → Bool)) ⊕ (V ⊕ ((V × V) ⊕
      (X × V × (V → Bool))))))))
    (fun
      | .inl false => .holdA
      | .inl true => .holdB
      | .inr (.inl (false, x, y)) => .uniqA x y
      | .inr (.inl (true, x, y)) => .uniqB x y
      | .inr (.inr (.inl (false, x, v))) => .fitA x v
      | .inr (.inr (.inl (true, x, v))) => .fitB x v
      | .inr (.inr (.inr (.inl (x, y, U)))) => .swing x y U
      | .inr (.inr (.inr (.inr (.inl v)))) => .door v
      | .inr (.inr (.inr (.inr (.inr (.inl (v, w)))))) => .two v w
      | .inr (.inr (.inr (.inr (.inr (.inr (x, v, U)))))) => .leave x v U)
    fun
      | .holdA => ⟨.inl false, rfl⟩
      | .holdB => ⟨.inl true, rfl⟩
      | .uniqA x y => ⟨.inr (.inl (false, x, y)), rfl⟩
      | .uniqB x y => ⟨.inr (.inl (true, x, y)), rfl⟩
      | .fitA x v => ⟨.inr (.inr (.inl (false, x, v))), rfl⟩
      | .fitB x v => ⟨.inr (.inr (.inl (true, x, v))), rfl⟩
      | .swing x y U => ⟨.inr (.inr (.inr (.inl (x, y, U)))), rfl⟩
      | .door v => ⟨.inr (.inr (.inr (.inr (.inl v)))), rfl⟩
      | .two v w => ⟨.inr (.inr (.inr (.inr (.inr (.inl (v, w)))))), rfl⟩
      | .leave x v U => ⟨.inr (.inr (.inr (.inr (.inr (.inr (x, v, U)))))), rfl⟩

instance [Listed C] (K : Nat) : Listed (Bar C K) :=
  Listed.onto (V := C ⊕ (Bool × C × Bool × Fin K))
    (fun
      | .inl r => .sel r
      | .inr (false, r, c, j) => .ask r c j
      | .inr (true, r, c, j) => .pass r c j)
    fun
      | .sel r => ⟨.inl r, rfl⟩
      | .ask r c j => ⟨.inr (false, r, c, j), rfl⟩
      | .pass r c j => ⟨.inr (true, r, c, j), rfl⟩

/-- Every finite type can be numbered. -/
theorem numbered [Listed X] : ∃ (m : Nat) (e : Fin m → X), (∀ i j, e i = e j → i = j) ∧
    ∀ x, ∃ i, e i = x := by
  have go : ∀ l : List X, ∃ (m : Nat) (e : Fin m → X), (∀ i j, e i = e j → i = j) ∧
      ∀ x, x ∈ l → ∃ i, e i = x := by
    intro l
    induction l with
    | nil => exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun x h => absurd h (List.not_mem_nil x)⟩
    | cons a l ih =>
      obtain ⟨m, e, inj, sur⟩ := ih
      by_cases h : ∃ i, e i = a
      · refine ⟨m, e, inj, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact sur x hx
      · refine ⟨m + 1, fun i => Fin.cases a e i, ?_, ?_⟩
        · intro i j
          refine Fin.cases ?_ (fun i => ?_) i
          · refine Fin.cases (fun _ => rfl) (fun j z => ?_) j
            exact absurd ⟨j, z.symm⟩ h
          · refine Fin.cases (fun z => ?_) (fun j z => ?_) j
            · exact absurd ⟨i, z⟩ h
            · exact congrArg Fin.succ (inj i j z)
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨0, rfl⟩
          · obtain ⟨i, hi⟩ := sur x hx
            exact ⟨i.succ, hi⟩
  obtain ⟨m, e, inj, sur⟩ := go Listed.all
  exact ⟨m, e, inj, fun x => sur x (Listed.complete x)⟩

end ListedOnes

/-! ### The plates and their rules -/

/-- All parts: main parts and bars. -/
abbrev Item (n : Nat) (X : Type) (K : Nat) := (Aux X ⊕ Fin n) ⊕ Bar (Clause (Fin n) X) K

section Plates

variable {n m K : Nat} {X : Type} (P : Puzzle (Fin n) X) (at_ : Fin K → Aux X ⊕ Fin n)
  (e : Fin m → Aux X ⊕ Bar (Clause (Fin n) X) K)

/-- What a plate is. -/
def item : Part m n → Item n X K
  | .hidden i => match e i with
    | .inl j => .inl (.inl j)
    | .inr b => .inr b
  | .loose v => .inl (.inr v)

/-- The places of a plate. The bars `ask` move from left to right, all others up and down. -/
def room : Item n X K → Int → Int → Prop
  | .inl i, x, z => x = 0 ∧ spot i z
  | .inr (.ask r _ j), x, z => z = 0 ∧ (x = 0 ∨ x = 1 ∨ x = 2) ∧ (x = 0 → named r (at_ j)) ∧
      (x = 2 → j.val + 1 < K)
  | .inr _, x, z => x = 0 ∧ (z = 0 ∨ z = 1)

/-- A bar `ask` at `x` and another part at the height `z` are in each other's way. -/
def hit (r : Clause (Fin n) X) (c : Bool) (j : Fin K) (x z : Int) : Item n X K → Prop
  | .inl i => i = at_ j ∧ x = 0 ∧ wrong P r i z
  | .inr (.sel s) => s = r ∧ j.val = 0 ∧ x = 1 ∧ z = bit c
  | .inr (.pass s d i) => s = r ∧ d = c ∧ ((i = j ∧ x = 2 ∧ z = 0) ∨ (j.val = i.val + 1 ∧ x = 1 ∧ z = 1))
  | .inr (.ask _ _ _) => False

/-- The pair rules in relative form. -/
def meet : Item n X K → Item n X K → Int → Int → Prop
  | .inr (.ask r c j), q, dx, dz => hit P at_ r c j dx (-dz) q
  | _, _, _, _ => False

/-- The rules for the plates. -/
def plates : Rules m n where
  wide := 2
  high := 3
  tall := by omega
  place p := room at_ (item e p)
  clash h q := meet P at_ (item e (.hidden h)) (item e q)

/-- The place of an item in the plane. -/
def put2 (s : Aux X ⊕ Fin n → Option Int) (b : Bar (Clause (Fin n) X) K → Int) : Item n X K → Option Spot
  | .inl i => (s i).map fun z => ⟨0, z⟩
  | .inr (.ask r c j) => some ⟨b (.ask r c j), 0⟩
  | .inr (.sel r) => some ⟨0, b (.sel r)⟩
  | .inr (.pass r c j) => some ⟨0, b (.pass r c j)⟩

/-- The arrangement of the plates. -/
def arrange (s : Aux X ⊕ Fin n → Option Int) (b : Bar (Clause (Fin n) X) K → Int) :
    Part m n → Option Spot := fun p => put2 s b (item e p)

end Plates

section Exact

variable {n m K : Nat} {X : Type} {P : Puzzle (Fin n) X} {at_ : Fin K → Aux X ⊕ Fin n}
  {e : Fin m → Aux X ⊕ Bar (Clause (Fin n) X) K}
  {s t : Aux X ⊕ Fin n → Option Int} {b d : Bar (Clause (Fin n) X) K → Int}

theorem item_onto (sur : ∀ x, ∃ i, e i = x) (q : Item n X K) : ∃ p, item e p = q := by
  match q with
  | .inl (.inl j) => obtain ⟨i, h⟩ := sur (.inl j); exact ⟨.hidden i, by simp [item, h]⟩
  | .inl (.inr v) => exact ⟨.loose v, rfl⟩
  | .inr b => obtain ⟨i, h⟩ := sur (.inr b); exact ⟨.hidden i, by simp [item, h]⟩

theorem item_hidden (sur : ∀ x, ∃ i, e i = x) (x : Bar (Clause (Fin n) X) K) :
    ∃ i, item e (.hidden i) = .inr x := by
  obtain ⟨i, h⟩ := sur (.inr x)
  exact ⟨i, by simp [item, h]⟩

theorem item_inj (inj : ∀ i j, e i = e j → i = j) {p q : Part m n} (h : item e p = item e q) :
    p = q := by
  have hid : ∀ i v, item e (.hidden i) ≠ .inl (.inr v) := by
    intro i v z
    simp only [item] at z
    cases a : e i <;> rw [a] at z <;> cases z
  match p, q with
  | .loose v, .loose w => cases h; rfl
  | .loose v, .hidden i => exact absurd h.symm (hid i v)
  | .hidden i, .loose v => exact absurd h (hid i v)
  | .hidden i, .hidden j =>
    have : e i = e j := by
      simp only [item] at h
      cases a : e i <;> cases b : e j <;> rw [a, b] at h <;> simp_all
    rw [inj i j this]

/-- All rules for the plates, item by item. -/
theorem fits_iff :
    Fits (rules P) at_ s b ↔ ((∀ q a, put2 s b q = some a → room at_ q a.x a.z) ∧
      ∀ r c j q a, put2 s b q = some a → ¬ hit P at_ r c j (b (.ask r c j)) a.z q) := by
  constructor
  · intro f
    refine ⟨?_, ?_⟩
    · intro q a h
      match q with
      | .inl i =>
        simp only [put2, Option.map_eq_some'] at h
        obtain ⟨z, h, rfl⟩ := h
        exact ⟨rfl, f.place i z h⟩
      | .inr (.ask r c j) =>
        cases h
        exact ⟨rfl, f.askAt r c j, f.name r c j, f.last r c j⟩
      | .inr (.sel r) => cases h; exact ⟨rfl, f.selAt r⟩
      | .inr (.pass r c j) => cases h; exact ⟨rfl, f.passAt r c j⟩
    · intro r c j q a h bad
      match q with
      | .inl i =>
        simp only [put2, Option.map_eq_some'] at h
        obtain ⟨z, h, rfl⟩ := h
        obtain ⟨rfl, x0, w⟩ := bad
        exact f.true_ r c j x0 z h w
      | .inr (.ask _ _ _) => exact bad
      | .inr (.sel s) =>
        cases h
        obtain ⟨rfl, j0, x1, z⟩ := bad
        exact f.head _ c j j0 x1 z
      | .inr (.pass s d i) =>
        cases h
        obtain ⟨rfl, rfl, ⟨rfl, x2, z⟩ | ⟨ji, x1, z⟩⟩ := bad
        · exact f.on _ _ _ x2 z
        · exact f.next _ _ i j ji z x1
  · rintro ⟨place, free⟩
    have bar : ∀ r c j, _ := fun r c j => place (.inr (.ask r c j)) _ rfl
    constructor
    · exact fun i z h => (place (.inl i) ⟨0, z⟩ (by simp [put2, h])).2
    · exact fun r => (place (.inr (.sel r)) _ rfl).2
    · exact fun r c j => (bar r c j).2.1
    · exact fun r c j => (place (.inr (.pass r c j)) _ rfl).2
    · exact fun r c j => (bar r c j).2.2.1
    · exact fun r c j => (bar r c j).2.2.2
    · exact fun r c j j0 x1 z => free r c j (.inr (.sel r)) _ rfl ⟨rfl, j0, x1, z⟩
    · exact fun r c j x0 z h w => free r c j (.inl (at_ j)) ⟨0, z⟩ (by simp [put2, h]) ⟨rfl, x0, w⟩
    · exact fun r c j x2 z => free r c j (.inr (.pass r c j)) _ rfl ⟨rfl, rfl, .inl ⟨rfl, x2, z⟩⟩
    · exact fun r c j k kj z x1 => free r c k (.inr (.pass r c j)) _ rfl ⟨rfl, rfl, .inr ⟨kj, x1, z⟩⟩

end Exact

end TakeApart
