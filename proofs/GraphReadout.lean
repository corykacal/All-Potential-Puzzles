/-!
A two-colour involution presentation. There are no restrictions on
the index sets or the edge predicate. The equality relation is the
least word congruence containing the specified relations. To detect
a missing edge we construct a separate action on four points for
that pair and verify that every defining relation acts trivially.
-/
namespace GraphReadout

abbrev Letter (M H : Type) := Sum M H
abbrev Word (M H : Type) := List (Letter M H)

variable {M H : Type}

def probe (i : M) (j : H) : Word M H := [.inl i,.inr j,.inl i,.inr j]

inductive Same (P : M → H → Prop) : Word M H → Word M H → Prop
  | refl (u) : Same P u u
  | symm {u v} : Same P u v → Same P v u
  | trans {u v w} : Same P u v → Same P v w → Same P u w
  | join {u v w z} : Same P u v → Same P w z → Same P (u ++ w) (v ++ z)
  | cancel (a : Letter M H) : Same P [a,a] []
  | edge (i j) : P i j → Same P (probe i j) []
  | fourth (i j) : Same P (probe i j ++ probe i j) []

def congruence (P : M → H → Prop) : Setoid (Word M H) where
  r := Same P
  iseqv := ⟨Same.refl,Same.symm,Same.trans⟩

def Presented (P : M → H → Prop) := Quotient (congruence P)

def ofWord (P : M → H → Prop) (w : Word M H) : Presented P :=
  Quotient.mk (congruence P) w

variable {P : M → H → Prop}

theorem induct {C : Presented P → Prop} (x : Presented P)
    (word : ∀ w, C (ofWord P w)) : C x :=
  Quotient.inductionOn (motive := C) x word

theorem sound {u v : Word M H} (h : Same P u v) : ofWord P u = ofWord P v :=
  Quotient.sound (s := congruence P) h

theorem exact_iff (u v : Word M H) : ofWord P u = ofWord P v ↔ Same P u v :=
  ⟨fun h => Quotient.exact (s := congruence P) h,sound⟩

instance : OfNat (Presented P) 1 := ⟨ofWord P []⟩

instance : Mul (Presented P) where
  mul x y := Quotient.liftOn₂ (s₁ := congruence P) (s₂ := congruence P) x y
    (fun u v => ofWord P (u ++ v)) (fun _ _ _ _ a b => sound (.join a b))

theorem mul_word (P : M → H → Prop) (u v : Word M H) :
    ofWord P u * ofWord P v = ofWord P (u ++ v) := rfl

theorem assoc (x y z : Presented P) : x*y*z = x*(y*z) := by
  induction x using induct with | word u =>
  induction y using induct with | word v =>
  induction z using induct with | word w =>
  simp only [mul_word,List.append_assoc]

theorem left (x : Presented P) : 1*x = x := by
  induction x using induct with | word u => rfl

theorem right (x : Presented P) : x*1 = x := by
  induction x using induct with | word u =>
  change ofWord P (u ++ []) = _
  rw [List.append_nil]

theorem reverse_left (P : M → H → Prop) (u : Word M H) :
    ofWord P u.reverse * ofWord P u = 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.reverse_cons,← mul_word]
    change ofWord P u.reverse * ofWord P [a] * (ofWord P [a] * ofWord P u) = _
    have twice : ofWord P [a] * ofWord P [a] = 1 := sound (.cancel a)
    rw [assoc,← assoc (ofWord P [a]),twice,left,ih]

theorem reverse_right (P : M → H → Prop) (u : Word M H) :
    ofWord P u * ofWord P u.reverse = 1 := by
  simpa only [List.reverse_reverse] using reverse_left P u.reverse

def inv (x : Presented P) : Presented P :=
  Quotient.liftOn (s := congruence P) x (fun u => ofWord P u.reverse) (by
    intro u v h
    have eq : ofWord P u = ofWord P v := sound h
    calc
      ofWord P u.reverse = ofWord P u.reverse * (ofWord P v * ofWord P v.reverse) := by
        rw [reverse_right,right]
      _ = ofWord P v.reverse := by rw [← assoc,← eq,reverse_left,left])

theorem linv (x : Presented P) : inv x * x = 1 := by
  induction x using induct with | word u => exact reverse_left P u

theorem rinv (x : Presented P) : x * inv x = 1 := by
  induction x using induct with | word u => exact reverse_right P u

def m (P : M → H → Prop) (i : M) := ofWord P [.inl i]
def h (P : M → H → Prop) (j : H) := ofWord P [.inr j]

theorem m_twice (P : M → H → Prop) (i : M) : m P i * m P i = 1 :=
  sound (.cancel (.inl i))

theorem h_twice (P : M → H → Prop) (j : H) : h P j * h P j = 1 :=
  sound (.cancel (.inr j))

theorem square (P : M → H → Prop) (i : M) (j : H) :
    let w := m P i * h P j * m P i * h P j
    w * w = 1 := sound (.fourth i j)

section Reindex

variable (f : M → M) (g : H → H)

def relabel : Letter M H → Letter M H
  | .inl i => .inl (f i)
  | .inr j => .inr (g j)

variable (pres : ∀ i j, P i j → P (f i) (g j))

include pres in
theorem same_map {u v : Word M H} (eq : Same P u v) :
    Same P (u.map (relabel f g)) (v.map (relabel f g)) := by
  induction eq with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | join _ _ a b => rw [List.map_append,List.map_append]; exact .join a b
  | cancel a => exact .cancel (relabel f g a)
  | edge i j yes => exact .edge _ _ (pres i j yes)
  | fourth i j => exact .fourth (f i) (g j)

include pres in
def rename (x : Presented P) : Presented P :=
  Quotient.liftOn (s := congruence P) x (fun w => ofWord P (w.map (relabel f g)))
    (fun _ _ eq => sound (same_map f g pres eq))

theorem rename_word (w : Word M H) :
    rename f g pres (ofWord P w) = ofWord P (w.map (relabel f g)) := rfl

theorem rename_mul (x y : Presented P) :
    rename f g pres (x*y) = rename f g pres x * rename f g pres y := by
  induction x using induct with | word u =>
  induction y using induct with | word v =>
  simp only [mul_word,rename_word,List.map_append]

theorem rename_m (i : M) : rename f g pres (m P i) = m P (f i) := rfl
theorem rename_h (j : H) : rename f g pres (h P j) = h P (g j) := rfl
theorem rename_one : rename f g pres 1 = 1 := rfl

end Reindex

/-! Projection to two generating reflections of the square. -/

abbrev Slot := Bool × Bool

def diagonal (on : Bool) (s : Slot) : Slot :=
  if on then (s.2,s.1) else s

def vertical (on : Bool) (s : Slot) : Slot :=
  if on then (!s.1,s.2) else s

def read (a b : Bool) (s : Slot) :=
  vertical b (diagonal a (vertical b (diagonal a s)))

theorem reflections : ∀ a b : Bool, ∀ s : Slot,
    diagonal a (diagonal a s) = s ∧ vertical b (vertical b s) = s ∧
    (read a b s = if a && b then (!s.1,!s.2) else s) ∧
    read a b (read a b s) = s := by
  rintro a b ⟨u,v⟩
  cases a <;> cases b <;> cases u <;> cases v <;> decide

section Projection

variable [DecidableEq M] [DecidableEq H] (i : M) (j : H)

def act : Word M H → Slot → Slot
  | [], s => s
  | .inl k :: w, s => act w (diagonal (decide (k = i)) s)
  | .inr l :: w, s => act w (vertical (decide (l = j)) s)

theorem act_join (u v : Word M H) (s : Slot) :
    act i j (u ++ v) s = act i j v (act i j u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => cases a <;> exact ih _

theorem act_cancel (a : Letter M H) (s : Slot) : act i j [a,a] s = s := by
  cases a with
  | inl k => exact (reflections (decide (k = i)) false s).1
  | inr l => exact (reflections false (decide (l = j)) s).2.1

theorem act_probe (k : M) (l : H) (s : Slot) :
    act i j (probe k l) s = if k = i ∧ l = j then (!s.1,!s.2) else s := by
  change read (decide (k = i)) (decide (l = j)) s = _
  rw [(reflections _ _ _).2.2.1]
  simp

theorem act_fourth (k : M) (l : H) (s : Slot) :
    act i j (probe k l ++ probe k l) s = s := by
  rw [act_join]
  exact (reflections (decide (k = i)) (decide (l = j)) s).2.2.2

theorem act_same (missing : ¬ P i j) {u v : Word M H} (eq : Same P u v) (s : Slot) :
    act i j u s = act i j v s := by
  induction eq generalizing s with
  | refl => rfl
  | symm _ ih => exact (ih s).symm
  | trans _ _ a b => exact (a s).trans (b s)
  | join _ _ a b => rw [act_join,act_join,a,b]
  | cancel x => exact act_cancel i j x s
  | edge k l yes =>
    have diff : ¬(k = i ∧ l = j) := by rintro ⟨rfl,rfl⟩; contradiction
    rw [act_probe,if_neg diff]; rfl
  | fourth k l => exact act_fourth i j k l s

/-- Each missing pair yields its own right action on the four slots.
    Equality of representatives follows from the relators alone. -/
def project (missing : ¬ P i j) (x : Presented P) (s : Slot) : Slot :=
  Quotient.liftOn (s := congruence P) x (fun u => act i j u s)
    (fun _ _ eq => act_same i j missing eq s)

theorem project_mul (missing : ¬ P i j) (x y : Presented P) (s : Slot) :
    project i j missing (x*y) s =
      project i j missing y (project i j missing x s) := by
  induction x using induct with | word u =>
  induction y using induct with | word v =>
  exact act_join i j u v s

theorem project_probe (missing : ¬ P i j) (k : M) (l : H) (s : Slot) :
    project i j missing (m P k * h P l * m P k * h P l) s =
      if k = i ∧ l = j then (!s.1,!s.2) else s := act_probe i j k l s

end Projection

theorem detect (P : M → H → Prop) (i : M) (j : H) :
    m P i * h P j * m P i * h P j = 1 ↔ P i j := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro missing
    letI := Classical.typeDecidableEq M
    letI := Classical.typeDecidableEq H
    have moved := project_probe i j missing i j (false,false)
    rw [eq,if_pos ⟨rfl,rfl⟩] at moved
    have impossible : (false,false) = (true,true) := moved
    contradiction
  exact fun edge => sound (.edge i j edge)

theorem exact_order (P : M → H → Prop) (i : M) (j : H) :
    let w := m P i * h P j * m P i * h P j
    (w ≠ 1 ∧ w*w = 1) ↔ ¬ P i j := by
  exact ⟨fun v yes => v.1 ((detect P i j).mpr yes),
    fun no => ⟨fun eq => no ((detect P i j).mp eq),square P i j⟩⟩


theorem commutator (P : M → H → Prop) (i : M) (j : H) :
    inv (m P i) * inv (h P j) * m P i * h P j = m P i * h P j * m P i * h P j := rfl

theorem commutes (P : M → H → Prop) (i : M) (j : H) :
    m P i * h P j = h P j * m P i ↔ P i j := by
  rw [← detect P i j]
  constructor
  · intro yes
    rw [yes,assoc _ (m P i) (m P i),m_twice,right,h_twice]
  intro yes
  calc
    m P i * h P j = (m P i * h P j * m P i * h P j) * (h P j * m P i) := by
      rw [← assoc _ (h P j) (m P i),assoc _ (h P j) (h P j),h_twice,right,
        assoc _ (m P i) (m P i),m_twice,right]
    _ = h P j * m P i := by rw [yes,left]

/-- Return several pair tests in a prescribed order. The probes need
    not commute with one another. -/
def batch (P : M → H → Prop) : List (M × H) → Presented P
  | [] => 1
  | (i,j)::ps => (m P i * h P j * m P i * h P j) * batch P ps

section Batch

variable [DecidableEq M] [DecidableEq H] (i : M) (j : H) (missing : ¬ P i j)

theorem unlisted {ps : List (M × H)} (no : (i,j) ∉ ps) (s : Slot) :
    project i j missing (batch P ps) s = s := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,l⟩ := p
    have diff : ¬(k = i ∧ l = j) := by
      rintro ⟨rfl,rfl⟩
      exact no (List.Mem.head _)
    rw [batch,project_mul,project_probe,if_neg diff]
    exact ih (fun e => no (List.Mem.tail _ e))

theorem listed {ps : List (M × H)} (nd : ps.Nodup) (yes : (i,j) ∈ ps) (s : Slot) :
    project i j missing (batch P ps) s = (!s.1,!s.2) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨k,l⟩ := p
    rw [batch,project_mul,project_probe]
    rcases List.mem_cons.mp yes with eq | mem
    · cases eq
      rw [if_pos ⟨rfl,rfl⟩,unlisted i j missing fresh]
    have diff : ¬(k = i ∧ l = j) := by rintro ⟨rfl,rfl⟩; contradiction
    rw [if_neg diff]
    exact ih tail mem

end Batch

/-- A duplicate-free list is accepted exactly when every pair is an edge. -/
theorem batch_detect (P : M → H → Prop) (ps : List (M × H)) (nd : ps.Nodup) :
    batch P ps = 1 ↔ ∀ p ∈ ps, P p.1 p.2 := by
  constructor
  · rintro eq ⟨i,j⟩ mem
    apply Classical.byContradiction
    intro missing
    letI := Classical.typeDecidableEq M
    letI := Classical.typeDecidableEq H
    have moved := listed i j missing nd mem (false,false)
    rw [eq] at moved
    have impossible : (false,false) = (true,true) := moved
    contradiction
  intro all
  clear nd
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [batch,(detect P i j).mpr (all _ (List.Mem.head _)),left]
    exact ih (fun k e => all k (List.Mem.tail _ e))

end GraphReadout
