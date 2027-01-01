/-!
Surviving omissions in staircase scripts. Z = 0, X = 1, Y = 2.
Deleting at most k letters can spoil at most k disjoint blocks.
An extra intact block supplies a closing gate if the last gate is lost.
-/
namespace StairUpper

def pairs : Nat → List Nat
  | 0 => []
  | r+1 => 1 :: 2 :: pairs r

def pattern (r : Nat) : List Nat := 0 :: (pairs r ++ [0])

def Safe (r k : Nat) (w : List Nat) :=
  ∀ v, v.Sublist w → w.length ≤ v.length+k → (pattern r).Sublist v

variable {A : Type} {k n m : Nat} {u v w b c : List A}

def blocks (b : List A) : Nat → List A
  | 0 => []
  | n+1 => b ++ blocks b n

def Survives (k : Nat) (u w : List A) :=
  ∀ v, v.Sublist w → w.length ≤ v.length + k → u.Sublist v

theorem blocks_length (b : List A) (n : Nat) :
    (blocks b n).length = n * b.length := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem blocks_last (b : List A) (n : Nat) :
    blocks b (n+1) = blocks b n ++ b := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    calc
      blocks b (n+2) = b ++ blocks b (n+1) := rfl
      _ = b ++ (blocks b n ++ b) := congrArg (b ++ ·) ih
      _ = blocks b (n+1) ++ b := (List.append_assoc _ _ _).symm

/-- Omissions are charged only once per damaged block. -/
theorem intact (kept : v.Sublist (blocks b n))
    (enough : (blocks b n).length + m ≤ v.length + n) :
    (blocks b m).Sublist v := by
  induction n generalizing v m with
  | zero =>
    have le := kept.length_le
    have : m = 0 := by omega
    subst m
    exact List.nil_sublist _
  | succ n ih =>
    cases m with
    | zero => exact List.nil_sublist _
    | succ m =>
      rw [blocks] at kept enough
      obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp kept
      rw [List.length_append,List.length_append] at enough
      by_cases full : b.length ≤ x.length
      · have eq := hx.eq_of_length_le full
        subst x
        exact (ih (m := m) hy (by omega)).append_left b
      · exact (ih (m := m+1) hy (by omega)).trans (List.sublist_append_right x y)

theorem extra (b : List A) (m k : Nat) :
    Survives k (blocks b m) (blocks b (m+k)) :=
  fun _ kept le => intact kept (by omega)

theorem join {u' w' : List A} (left : Survives k u w) (right : Survives k u' w') :
    Survives k (u ++ u') (w ++ w') := by
  intro v kept le
  obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp kept
  rw [List.length_append,List.length_append] at le
  have a := hx.length_le
  have d := hy.length_le
  exact (left x hx (by omega)).append (right y hy (by omega))

theorem weaken (target : u.Sublist v) (safe : Survives k v w) :
    Survives k u w := fun t kept le => target.trans (safe t kept le)

/-- The terminal piece need only be a subsequence of one block.
    If it suffers any deletion the earlier blocks pay for a spare. -/
theorem terminal (tail : c.Sublist b) (m k : Nat) :
    Survives k (blocks b m ++ c) (blocks b (m+k) ++ c) := by
  intro v kept le
  obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp kept
  rw [List.length_append,List.length_append] at le
  by_cases full : c.length ≤ y.length
  · have eq := hy.eq_of_length_le full
    subst y
    exact (extra b m k x hx (by omega)).append_right c
  · have spare : (blocks b (m+1)).Sublist x := intact hx (by omega)
    rw [blocks_last] at spare
    exact ((tail.append_left _).trans spare).trans (List.sublist_append_left x y)

theorem blocks_sub (sub : c.Sublist b) (n : Nat) :
    (blocks c n).Sublist (blocks b n) := by
  induction n with
  | zero => exact List.Sublist.slnil
  | succ n ih => exact sub.append ih

/-- Two separate copies of the same gate, with a periodic payload. -/
theorem separated (c b : List A) (r k : Nat) :
    Survives k (c ++ blocks b r ++ c)
      (blocks c (k+1) ++ blocks b (r+k) ++ blocks c (k+1)) := by
  have gate : Survives k c (blocks c (k+1)) := by
    simpa only [Nat.one_add,blocks,List.append_nil] using extra c 1 k
  exact join (join gate (extra b r k)) gate

/-- When there is at least one payload block, the first gate can
    share the repeated block, and its later copies can be skipped. -/
theorem interleaved (c b : List A) (r k : Nat) (pos : 1 ≤ r) :
    Survives k (c ++ blocks b r ++ c)
      (blocks (c ++ b) (r+k) ++ c) := by
  apply weaken _ (terminal (List.sublist_append_left c b) r k)
  apply List.Sublist.append_right
  cases r with
  | zero => omega
  | succ n =>
    rw [blocks,blocks,List.append_assoc]
    exact ((blocks_sub (List.sublist_append_right c b) n).append_left b).append_left c

def padded (r k : Nat) :=
  blocks [0] (k+1) ++ blocks [1,2] (r+k) ++ blocks [0] (k+1)

def periodic (r k : Nat) :=
  blocks [0,1,2] (r+k) ++ [0]

theorem pairs_blocks (r : Nat) : pairs r = blocks [1,2] r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pairs,ih]; rfl

theorem pattern_blocks (r : Nat) : pattern r = [0] ++ blocks [1,2] r ++ [0] := by
  rw [pattern,pairs_blocks]
  rfl

theorem padded_safe (r k : Nat) : Safe r k (padded r k) := by
  unfold Safe
  rw [pattern_blocks]
  exact separated [0] [1,2] r k

theorem periodic_safe (r k : Nat) (pos : 1 ≤ r) : Safe r k (periodic r k) := by
  unfold Safe
  rw [pattern_blocks]
  exact interleaved [0] [1,2] r k pos

theorem padded_length (r k : Nat) :
    (padded r k).length = 2*r + 2 + 4*k := by
  simp only [padded,List.length_append,blocks_length,List.length_cons,List.length_nil]
  omega

theorem periodic_length (r k : Nat) :
    (periodic r k).length = 3*r + 1 + 3*k := by
  simp only [periodic,List.length_append,blocks_length,List.length_cons,List.length_nil]
  omega

/-- The script achieving the smaller upper bound. -/
def script (r k : Nat) : List Nat :=
  if k ≤ r - 1 then padded r k else periodic r k

theorem script_safe (r k : Nat) (pos : 1 ≤ r) : Safe r k (script r k) := by
  unfold script
  split
  · exact padded_safe r k
  · exact periodic_safe r k pos

theorem script_length (r k : Nat) (pos : 1 ≤ r) :
    (script r k).length = 2*r + 2 + 3*k + min k (r-1) := by
  unfold script
  split
  · rw [padded_length]; omega
  · rw [periodic_length]; omega

theorem upper (r k : Nat) (pos : 1 ≤ r) :
    ∃ w, Safe r k w ∧ w.length = 2*r + 2 + 3*k + min k (r-1) :=
  ⟨script r k,script_safe r k pos,script_length r k pos⟩

end StairUpper
