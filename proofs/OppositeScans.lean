/-!
Prepend proofs/ThreePass.lean. The group may be infinite or nonabelian.
Either scan order and all three intervening or boundary constants are
allowed. The automaton statement uses deterministic actions injective
on live transitions, with at most one final state. No regularity
hypothesis or group realization of arbitrary automata is required.
-/

namespace OppositeScans
open ThreePass ThreePass.Group
variable {G A S : Type} [Group G]

abbrev Language (A : Type) := List A → Prop

def Rectangle (L : Language A) :=
  ∀ u v w t, L (u++v) → L (w++v) → L (w++t) → L (u++t)

def Forward (a : List A → G) :=
  ∀ u v, a (u++v) = a u * a v

def Backward (a : List A → G) :=
  ∀ u v, a (u++v) = a v * a u

theorem inv_only {a b : G} (h : a*b = 1) : b = inv a :=
  cancel_left (h.trans (rinv a).symm)

theorem inv_inv (a : G) : inv (inv a) = a := (inv_only (linv a)).symm

theorem inv_mul (a b : G) : inv (a*b) = inv b * inv a := by
  symm
  apply inv_only
  rw [← assoc,assoc a b,rinv,right,rinv]

theorem strip (a b c d : G) : a*b*c = d ↔ b = inv a*d*inv c := by
  constructor
  · intro h
    subst d
    rw [← assoc,← assoc,linv,left,assoc,rinv,right]
  · intro h
    subst b
    rw [← assoc,← assoc,rinv,left,assoc,linv,right]

theorem rotate (a b c d : G) : a*c*b = d ↔ b*inv d*a = inv c := by
  constructor
  · intro h
    subst d
    rw [inv_mul,inv_mul,← assoc,rinv,left,assoc,linv,right]
  · intro h
    have e := (strip b (inv d) a (inv c)).mp h
    have q := congrArg inv e
    simpa only [inv_inv,inv_mul,assoc] using q.symm

def twist (c : G) (b : List A → G) (w : List A) :=
  c * inv (b w) * inv c

theorem twist_forward {b : List A → G} (rev : Backward b) (c : G) :
    Forward (twist c b) := by
  intro u v
  unfold Backward at rev
  simp only [twist,rev,inv_mul,assoc]
  rw [← assoc (inv c) c,linv,left]

theorem normalized (a b : List A → G) (c d : G) (w : List A) :
    a w*c*b w = d ↔ a w * inv (twist c b w) = d*inv c := by
  have z : inv (twist c b w) = c*b w*inv c := by
    simp only [twist,inv_mul,inv_inv,assoc]
  rw [z,← assoc,← assoc]
  exact ⟨fun h => by rw [h],fun h => cancel_right h⟩

def Hit (a b : Scan A G) (l m r d : G) (w : List A) :=
  l * a.read w * m * b.read w * r = d

def Opposed (a b : Scan A G) :=
  (Forward a.read ∧ Backward b.read) ∨ (Backward a.read ∧ Forward b.read)

theorem normalize {a b : Scan A G} (opp : Opposed a b) (l m r d : G) :
    ∃ (f g : List A → G) (c : G), Forward f ∧ Forward g ∧
      ∀ w, Hit a b l m r d w ↔ f w * inv (g w) = c := by
  let k := inv l * d * inv r
  have mid (w : List A) : Hit a b l m r d w ↔ a.read w*m*b.read w = k := by
    unfold Hit
    rw [assoc l,assoc l]
    exact strip _ _ _ _
  rcases opp with ⟨f,g⟩ | ⟨g,f⟩
  · exact ⟨a.read,twist m b.read,k*inv m,f,twist_forward g m,
      fun w => (mid w).trans (normalized _ _ _ _ _)⟩
  · exact ⟨b.read,twist (inv k) a.read,inv m*inv (inv k),f,twist_forward g _,
      fun w => (mid w).trans ((rotate _ _ _ _).trans (normalized _ _ _ _ _))⟩

def leftKey (f g : List A → G) (c : G) (u : List A) :=
  inv (f u) * c * g u

def rightKey (f g : List A → G) (v : List A) := f v * inv (g v)

theorem keys {f g : List A → G} (F : Forward f) (B : Forward g)
    (c : G) (u v : List A) :
    f (u++v) * inv (g (u++v)) = c ↔ leftKey f g c u = rightKey f g v := by
  rw [F u v,B u v,inv_mul,← assoc,assoc (f u),strip,inv_inv]
  exact eq_comm

theorem rectangle_of_keys (L : Language A) (l r : List A → S)
    (test : ∀ u v, L (u++v) ↔ l u = r v) : Rectangle L := by
  intro u v w t uv wv wt
  exact (test u t).mpr (((test u v).mp uv).trans
    (((test w v).mp wv).symm.trans ((test w t).mp wt)))

theorem rectangle {a b : Scan A G} (opp : Opposed a b) (l m r d : G) :
    Rectangle (Hit a b l m r d) := by
  obtain ⟨f,g,c,F,B,norm⟩ := normalize opp l m r d
  exact rectangle_of_keys _ (leftKey f g c) (rightKey f g)
    (fun u v => (norm _).trans (keys F B c u v))

def residual (L : Language A) (u : List A) : Language A := fun v => L (u++v)
def Live (r : Language A) := ∃ v, r v

variable {L : Language A} {u w v : List A}

theorem common_suffix (rect : Rectangle L) (a : L (u++v)) (b : L (w++v)) :
    residual L u = residual L w := by
  funext t
  apply propext
  exact ⟨rect w v u t b a,rect u v w t a b⟩

theorem live_iff (rect : Rectangle L) (live : Live (residual L u)) :
    residual L u = residual L w ↔ ∃ v, L (u++v) ∧ L (w++v) := by
  constructor
  · intro e
    obtain ⟨v,h⟩ := live
    exact ⟨v,h,show residual L w v from e ▸ h⟩
  · rintro ⟨v,a,b⟩
    exact common_suffix rect a b

theorem accepting (rect : Rectangle L) (a : L u) (b : L w) :
    residual L u = residual L w :=
  common_suffix (v := []) rect (by simpa using a) (by simpa using b)

theorem suffix_injective (rect : Rectangle L)
    (eq : residual L (u++v) = residual L (w++v))
    (live : Live (residual L (u++v))) : residual L u = residual L w := by
  obtain ⟨t,a,b⟩ := (live_iff rect live).mp eq
  rw [List.append_assoc] at a b
  exact common_suffix rect a b

theorem letter_injective (rect : Rectangle L) (x : A)
    (eq : residual L (u++[x]) = residual L (w++[x]))
    (live : Live (residual L (u++[x]))) : residual L u = residual L w :=
  suffix_injective rect eq live

/-- Deterministic action with a possible dead sink. Injectivity is
    required only when the successor is live. An empty language may
    have no final state. -/
structure Machine (A S : Type) where
  start : S
  step : S → A → S
  good : S → Prop
  final : S → Prop
  back : ∀ p x, good (step p x) → good p
  inject : ∀ p q x, good (step p x) → step p x = step q x → p = q
  success : ∀ p, final p → good p
  unique : ∀ p q, final p → final q → p = q

namespace Machine
variable (M : Machine A S)

def run (p : S) : List A → S
  | [] => p
  | x::l => run (M.step p x) l

def accepts (u : List A) := M.final (M.run M.start u)

theorem append (p : S) (u v : List A) :
    M.run p (u++v) = M.run (M.run p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons x _ ih => exact ih (M.step p x)

theorem pullback (p : S) (v : List A) (live : M.good (M.run p v)) : M.good p := by
  induction v generalizing p with
  | nil => exact live
  | cons x v ih => exact M.back p x (ih (M.step p x) live)

theorem run_injective (p q : S) (v : List A)
    (live : M.good (M.run p v)) (eq : M.run p v = M.run q v) : p = q := by
  induction v generalizing p q with
  | nil => exact eq
  | cons x v ih =>
    exact M.inject p q x (M.pullback _ v live) (ih (M.step p x) (M.step q x) live eq)

theorem meet (a : M.accepts (u++v)) (b : M.accepts (w++v)) :
    M.run M.start u = M.run M.start w := by
  unfold accepts at a b
  rw [M.append] at a b
  exact M.run_injective _ _ v (M.success _ a) (M.unique _ _ a b)

theorem rectangular : Rectangle M.accepts := by
  intro u v w t a b h
  have e := M.meet a b
  unfold accepts at h ⊢
  rw [M.append,e,← M.append]
  exact h

end Machine

/-- The accessible residuals, including the empty residual if it occurs. -/
abbrev State (L : Language A) := { r : Language A // ∃ u, r = residual L u }

def reached (L : Language A) (u : List A) : State L :=
  ⟨residual L u,u,rfl⟩

def derivative (r : State L) (x : A) : State L := by
  refine ⟨fun v => r.val (x::v),?_⟩
  obtain ⟨u,e⟩ := r.property
  refine ⟨u++[x],?_⟩
  funext v
  simp [e,residual]

theorem derivative_reached (L : Language A) (u : List A) (x : A) :
    derivative (reached L u) x = reached L (u++[x]) := by
  apply Subtype.ext
  funext v
  simp [derivative,reached,residual]

def minimal (rect : Rectangle L) : Machine A (State L) where
  start := reached L []
  step := derivative
  good := fun p => Live p.val
  final := fun p => p.val []
  back := by
    rintro p x ⟨v,h⟩
    exact ⟨x::v,h⟩
  inject := by
    intro p q x live eq
    obtain ⟨u,e⟩ := p.property
    obtain ⟨w,d⟩ := q.property
    have a : p = reached L u := Subtype.ext e
    have b : q = reached L w := Subtype.ext d
    change Live (derivative p x).val at live
    rw [a,derivative_reached] at live
    rw [a,b,derivative_reached,derivative_reached] at eq
    exact Subtype.ext (e.trans ((letter_injective rect x (congrArg Subtype.val eq) live).trans d.symm))
  success := fun _ h => ⟨[],h⟩
  unique := by
    intro p q hp hq
    obtain ⟨u,e⟩ := p.property
    obtain ⟨w,d⟩ := q.property
    have hu : L u := by simpa [e,residual] using hp
    have hw : L w := by simpa [d,residual] using hq
    exact Subtype.ext (e.trans ((accepting rect hu hw).trans d.symm))

theorem run_residual (rect : Rectangle L) (u v : List A) :
    (minimal rect).run (reached L u) v = reached L (u++v) := by
  induction v generalizing u with
  | nil => simp [Machine.run]
  | cons x v ih =>
    change (minimal rect).run (derivative (reached L u) x) v = _
    rw [derivative_reached,ih]
    simp

theorem recognizes (rect : Rectangle L) : (minimal rect).accepts = L := by
  funext v
  change ((minimal rect).run (reached L []) v).val [] = L v
  rw [run_residual]
  simp [reached,residual]

theorem machine_iff (L : Language A) :
    (∃ (S : Type) (M : Machine A S), M.accepts = L) ↔ Rectangle L := by
  constructor
  · rintro ⟨_,M,rfl⟩
    exact M.rectangular
  · exact fun rect => ⟨_,minimal rect,recognizes rect⟩

theorem scan_machine {a b : Scan A G} (opp : Opposed a b) (l m r d : G) :
    ∃ (S : Type) (M : Machine A S), M.accepts = Hit a b l m r d :=
  (machine_iff _).mpr (rectangle opp _ _ _ _)

/-- Forward multiplicativity also fixes the empty word. -/
theorem forward_nil {f : List A → G} (h : Forward f) : f [] = 1 := by
  apply cancel_left (z := f [])
  exact (h [] []).symm.trans (right _).symm

/-- In any rectangular language the quotient by live residuals is
    preserved and reflected by extending along an accepted suffix. -/
theorem step_reflects (rect : Rectangle L) (live : Live (residual L (u++v))) :
    residual L (u++v) = residual L (w++v) ↔ residual L u = residual L w := by
  refine ⟨fun h => suffix_injective rect h live,?_⟩
  intro e
  funext t
  simpa only [residual,List.append_assoc] using congrFun e (v++t)

/-! Extend a live-injective machine to total bijections. A failed step
    enters an infinite tail and no further input can make it accept.
    A second tail provides missing predecessors to make each letter
    surjective. These two operations need no cardinality argument. -/
abbrev Tail (S : Type) := Sum S (S × Nat)

def Injects (f : S → S) := ∀ p q, f p = f q → p = q
def Onto (f : S → S) := ∀ q, ∃ p, f p = q

noncomputable def escape (M : Machine A S) (x : A) : Tail S → Tail S
  | .inl p => @ite _ (M.good (M.step p x)) (Classical.propDecidable _)
      (.inl (M.step p x)) (.inr (p,0))
  | .inr (p,n) => .inr (p,n+1)

theorem escape_injective (M : Machine A S) (x : A) : Injects (escape M x) := by
  rintro (p | ⟨p,n⟩) (q | ⟨q,m⟩) eq
  · simp only [escape] at eq
    split at eq <;> split at eq
    · exact congrArg Sum.inl (M.inject p q x (by assumption) (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · simpa using eq
  · simp only [escape] at eq
    split at eq <;> simp at eq
  · simp only [escape] at eq
    split at eq <;> simp at eq
  · simpa [escape] using eq

noncomputable def complete (f : S → S) : Tail S → Tail S
  | .inl p => .inl (f p)
  | .inr (p,n) =>
    @ite _ (∃ q, f q = p) (Classical.propDecidable _) (.inr (p,n))
      (match n with | 0 => .inl p | m+1 => .inr (p,m))

theorem complete_onto (f : S → S) : Onto (complete f) := by
  rintro (p | ⟨p,n⟩)
  · by_cases h : ∃ q, f q = p
    · obtain ⟨q,rfl⟩ := h
      exact ⟨.inl q,rfl⟩
    · exact ⟨.inr (p,0),by simp [complete,h]⟩
  · by_cases h : ∃ q, f q = p
    · exact ⟨.inr (p,n),by simp [complete,h]⟩
    · exact ⟨.inr (p,n+1),by simp [complete,h]⟩

theorem complete_injective {f : S → S} (inj : Injects f) : Injects (complete f) := by
  rintro (p | ⟨p,n⟩) (q | ⟨q,m⟩) eq
  · exact congrArg Sum.inl (inj p q (Sum.inl.inj eq))
  · cases m <;> simp only [complete] at eq <;> split at eq <;> try contradiction
    exact False.elim (by apply (by assumption : ¬ ∃ r, f r = q); exact ⟨p,Sum.inl.inj eq⟩)
  · cases n <;> simp only [complete] at eq <;> split at eq <;> try contradiction
    exact False.elim (by apply (by assumption : ¬ ∃ r, f r = p); exact ⟨q,(Sum.inl.inj eq).symm⟩)
  · have same : p = q := by
      cases n <;> cases m <;> simp only [complete] at eq <;>
        split at eq <;> split at eq <;> simp at eq <;> simp_all
    subst q
    by_cases e : ∃ r, f r = p
    · simpa [complete,e] using eq
    · cases n <;> cases m <;> simp [complete,e] at eq ⊢ <;> assumption

def wins (M : Machine A S) : Tail S → Prop
  | .inl p => M.final p
  | .inr _ => False

def walk (step : A → S → S) (s : S) : List A → S
  | [] => s
  | x::w => walk step (step x s) w

theorem lost (M : Machine A S) (p : S) (n : Nat) (w : List A) :
    ¬ wins M (walk (escape M) (.inr (p,n)) w) := by
  induction w generalizing n with
  | nil => exact id
  | cons _ _ ih => exact ih (n+1)

theorem simulate (M : Machine A S) (p : S) (w : List A) :
    wins M (walk (escape M) (.inl p) w) ↔ M.final (M.run p w) := by
  induction w generalizing p with
  | nil => exact Iff.rfl
  | cons x w ih =>
    rw [walk,escape,Machine.run]
    split
    · exact ih _
    · rename_i dead
      exact iff_of_false (lost M p 0 w)
        (fun ok => dead (M.pullback _ w (M.success _ ok)))

theorem complete_walk (step : A → S → S) (p : S) (w : List A) :
    walk (fun x => complete (step x)) (.inl p) w = .inl (walk step p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons x _ ih => exact ih (step x p)

def completedWin (M : Machine A S) : Tail (Tail S) → Prop
  | .inl p => wins M p
  | .inr _ => False

theorem completed_unique (M : Machine A S) : ∀ p q,
    completedWin M p → completedWin M q → p = q := by
  rintro ((p | p) | p) ((q | q) | q) h k <;>
    simp only [completedWin,wins] at h k <;> try contradiction
  rw [M.unique p q h k]

/-- The full permutation characterization. The state space can grow
    even for a finite-state source. -/
theorem permutation_iff (L : Language A) :
    Rectangle L ↔ ∃ (S : Type) (s : S) (step : A → S → S) (endTest : S → Prop),
      (∀ x, Injects (step x) ∧ Onto (step x)) ∧
      (∀ p q, endTest p → endTest q → p = q) ∧
      ∀ w, L w ↔ endTest (walk step s w) := by
  constructor
  · intro rect
    let M := minimal rect
    refine ⟨Tail (Tail (State L)),.inl (.inl M.start),fun x => complete (escape M x),
      completedWin M,fun x => ⟨complete_injective (escape_injective M x),complete_onto _⟩,
      completed_unique M,?_⟩
    intro w
    rw [complete_walk]
    exact (congrFun (recognizes rect) w).symm.to_iff.trans (simulate M M.start w).symm
  · rintro ⟨S,s,step,test,bij,unique,recog⟩
    let M : Machine A S :=
      ⟨s,fun p x => step x p,fun _ => True,test,
       fun _ _ _ => trivial,fun p q x _ => (bij x).1 p q,fun _ _ => trivial,unique⟩
    have eq (w : List A) (p : S) : M.run p w = walk step p w := by
      induction w generalizing p with
      | nil => rfl
      | cons x _ ih => exact ih (step x p)
    refine (machine_iff L).mp ?_
    refine ⟨S,M,?_⟩
    funext w
    apply propext
    change test (M.run s w) ↔ L w
    rw [eq]
    exact (recog w).symm

/-! A sufficient group implementation of the machine. Assume each
    state is represented by a distinct marker, and a letter conjugates
    the current marker to its successor. -/

def readLetters (code : A → G) : List A → G
  | [] => 1
  | x::w => code x * readLetters code w

theorem read_forward (code : A → G) : Forward (readLetters code) := by
  intro u v
  induction u with
  | nil => simp [readLetters,left]
  | cons x _ ih => simp [readLetters,ih,assoc]

def direct (code : A → G) : Scan A G :=
  ⟨readLetters code,rfl,Or.inl (read_forward code)⟩

def undo (code : A → G) : Scan A G where
  read := fun w => inv (readLetters code w)
  nil := by simpa only [readLetters,left] using (rinv (1 : G))
  direction := Or.inr (fun u v => by simp only [read_forward code u v,inv_mul])

theorem undo_direct (code : A → G) : Opposed (undo code) (direct code) := by
  right
  refine ⟨?_,read_forward code⟩
  intro u v
  simp only [undo,read_forward code u v,inv_mul]

theorem transport (code : A → G) (step : A → S → S) (mark : S → G)
    (moves : ∀ x s, inv (code x) * mark s * code x = mark (step x s))
    (s : S) (w : List A) :
    inv (readLetters code w) * mark s * readLetters code w = mark (walk step s w) := by
  induction w generalizing s with
  | nil =>
    have h : inv (1 : G) = 1 := by simpa only [left] using (rinv (1 : G))
    simp [readLetters,h,left,right,walk]
  | cons x w ih =>
    rw [readLetters,inv_mul,walk,← ih,← moves]
    simp only [assoc]

theorem marker_scan (code : A → G) (step : A → S → S) (mark : S → G)
    (faithful : ∀ p q, mark p = mark q → p = q)
    (moves : ∀ x s, inv (code x) * mark s * code x = mark (step x s))
    (start finish : S) (w : List A) :
    Hit (undo code) (direct code) 1 (mark start) 1 (mark finish) w ↔
      walk step start w = finish := by
  simp only [Hit,undo,direct,left,right,transport code step mark moves]
  exact ⟨faithful _ _,congrArg mark⟩

end OppositeScans
