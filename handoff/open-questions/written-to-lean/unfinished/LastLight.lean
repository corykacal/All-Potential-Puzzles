-- WORK IN PROGRESS: 0 sorry left
-- open: the bound for the tracks of the note and the existence of a play. The upper bound enough for any tracks is finished. Imports NestedTracks.lean
import NestedTracks
set_option autoImplicit false
namespace LastLight

/-! ## Tracks, plays and lights -/

/-- Follow a path from height x straight to each height of the list in turn. This is the height
after t unit steps. -/
def heightAt : Nat → List Nat → Nat → Nat
  | x, [], _ => x
  | x, y::l, t =>
    if x ≤ y then if t < y-x then x+t else heightAt y l (t-(y-x))
    else if t < x-y then x-t else heightAt y l (t-(x-y))

/-- The number of unit steps of that path. -/
def size : Nat → List Nat → Nat
  | _, [] => 0
  | x, y::l => (if x ≤ y then y-x else x-y)+size y l

/-- The height where the path ends. -/
def final : Nat → List Nat → Nat
  | x, [] => x
  | _, y::l => final y l

/-- All followers are on their tracks and at one height y. Track i starts at height 0, runs
through the turns `turns i` and then climbs to H. -/
def Level (n H : Nat) (turns : Nat → List Nat) (p : Nat → Nat) (y : Nat) : Prop :=
  ∀ i, i < n → p i ≤ size 0 (turns i++[H]) ∧ heightAt 0 (turns i++[H]) (p i) = y

/-- In one beat every follower moves one place along its own track, forward or backward. -/
def Beat (n : Nat) (p q : Nat → Nat) : Prop := ∀ i, i < n → q i = p i+1 ∨ p i = q i+1

/-- A play of k beats. Follower i is at place w s i after s beats. All followers start at the
first place, keep one common height after every beat and end at the last place. -/
structure Play (n H : Nat) (turns : Nat → List Nat) (w : Nat → Nat → Nat) (k : Nat) : Prop where
  start : ∀ i, i < n → w 0 i = 0
  done : ∀ i, i < n → w k i = size 0 (turns i++[H])
  level : ∀ s, s ≤ k → ∃ y, Level n H turns (w s) y
  beat : ∀ s, s < k → Beat n (w s) (w (s+1))

/-- The number of lights that are on. Light i is on when its follower is strictly past the last
turn, so on the final climb. -/
def lit (turns : Nat → List Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lit turns p n+if size 0 (turns n) < p n then 1 else 0

/-- r is the largest loss of the play, the largest drop of the number of lights from some moment
to a later one. -/
def Loss (n : Nat) (turns : Nat → List Nat) (w : Nat → Nat → Nat) (k r : Nat) : Prop :=
  (∃ j i, j ≤ i ∧ i ≤ k ∧ lit turns (w j) n = lit turns (w i) n+r) ∧
  ∀ j i, j ≤ i → i ≤ k → lit turns (w j) n ≤ lit turns (w i) n+r

/-- Cross q times between the heights x and y, starting at x. -/
def cross (x y : Nat) : Nat → List Nat
  | 0 => []
  | q+1 => y::cross y x q

/-- The tracks of the note with general numbers. Track i climbs to H-(i+1), descends to a+1,
crosses q i times between a+1 and a and continues down to i+1. The last climb leads to H. -/
def family (H a : Nat) (q : Nat → Nat) (i : Nat) : List Nat :=
  [H-(i+1),a+1]++cross (a+1) a (q i)++[i+1]

/-- The numbers of crossings in the note, five on the first track and three on the others. -/
def teeth (i : Nat) : Nat := if i = 0 then 5 else 3

/-- Both tracks of the table in the note, for n = 2. -/
example : (List.range 22).map (heightAt 0 (family 7 3 teeth 0++[7])) =
      (List.range 22).map (heightAt 0 [6,3,4,3,4,1,7]) ∧
    (List.range 16).map (heightAt 0 (family 7 3 teeth 1++[7])) =
      (List.range 16).map (heightAt 0 [5,3,4,2,7]) ∧
    (List.range 22).map (heightAt 0 [6,3,4,3,4,1,7]) =
      [0,1,2,3,4,5,6,5,4,3,4,3,4,3,2,1,2,3,4,5,6,7] ∧
    size 0 (family 7 3 teeth 0++[7]) = 21 ∧ size 0 (family 7 3 teeth 1++[7]) = 15 := by decide

/-! ## Any tracks that end in a climb -/

theorem size_append (l r : List Nat) : ∀ x, size x (l++r) = size x l+size (final x l) r := by
  induction l with
  | nil => intro x; simp [size,final]
  | cons y l ih =>
    intro x
    have := ih y
    simp only [List.cons_append,List.append_eq,size,final]
    omega

theorem height_append (l r : List Nat) : ∀ x t, size x l ≤ t →
    heightAt x (l++r) t = heightAt (final x l) r (t-size x l) := by
  induction l with
  | nil => intro x t _; simp [size,final]
  | cons y l ih =>
    intro x t h
    simp only [size] at h
    simp only [List.cons_append,List.append_eq,heightAt,size,final]
    split
    · rename_i c
      rw [if_pos c] at h
      rw [if_neg (by omega),← Nat.sub_sub,ih y _ (by omega)]
    · rename_i c
      rw [if_neg c] at h
      rw [if_neg (by omega),← Nat.sub_sub,ih y _ (by omega)]

/-- On the last climb the height and the missing steps add up to H. -/
theorem climb {l : List Nat} {H t : Nat} (up : final 0 l ≤ H) (lo : size 0 l ≤ t)
    (hi : t ≤ size 0 (l++[H])) : heightAt 0 (l++[H]) t+(size 0 (l++[H])-t) = H ∧
      size 0 (l++[H]) = size 0 l+(H-final 0 l) := by
  have e : size 0 (l++[H]) = size 0 l+(H-final 0 l) := by
    rw [size_append]; simp [size,up]
  rw [e] at hi
  refine ⟨?_,e⟩
  rw [e,height_append l [H] 0 t lo]
  simp only [heightAt,if_pos up]
  split <;> omega

section
variable {n H : Nat} {turns : Nat → List Nat} {w : Nat → Nat → Nat} {k : Nat}

theorem lit_le (turns : Nat → List Nat) (p : Nat → Nat) (n : Nat) : lit turns p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [lit]; split <;> omega

theorem lit_all {p : Nat → Nat} : lit turns p n = n ↔ ∀ i, i < n → size 0 (turns i) < p i := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero i),fun _ => rfl⟩
  | succ n ih =>
    have le := lit_le turns p n
    simp only [lit]
    constructor
    · intro h i hi
      split at h
      · rename_i c
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
        · exact ih.mp (by omega) i a
        · exact c
      · omega
    · intro h
      rw [if_pos (h n (Nat.lt_succ_self n)),ih.mpr fun i hi => h i (by omega)]

theorem lit_congr {p q : Nat → Nat} (h : ∀ i, i < n → p i = q i) : lit turns p n = lit turns q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lit]; rw [ih fun i hi => h i (by omega),h n (Nat.lt_succ_self n)]

/-- Places change by at most one in a beat. -/
theorem near (h : ∀ s, s < k → Beat n (w s) (w (s+1))) {i : Nat} (hi : i < n) {s : Nat} (r : Nat) :
    s+r ≤ k → w (s+r) i ≤ w s i+r := by
  induction r with
  | zero => intro _; exact Nat.le_refl _
  | succ r ih =>
    intro le
    have := h (s+r) (by omega) i hi
    have := ih (by omega)
    show w (s+r+1) i ≤ _
    omega

/-- **One light less than all is the most that must be lost.** Take any n tracks that end in a
climb. Every play can be changed, without more beats, into one that never loses more than n-1
lights. From the first moment with all lights on the bar just goes straight up. -/
theorem enough (pos : 0 < n) (up : ∀ i, i < n → final 0 (turns i) < H)
    (play : Play n H turns w k) : ∃ w' k', k' ≤ k ∧ Play n H turns w' k' ∧
      ∀ j i, j ≤ i → i ≤ k' → lit turns (w' j) n ≤ lit turns (w' i) n+(n-1) := by
  have atEnd : lit turns (w k) n = n := lit_all.mpr fun i hi => by
    have := climb (Nat.le_of_lt (up i hi)) (Nat.le_add_right (size 0 (turns i)) (H-final 0 (turns i)))
      (by rw [size_append]; simp [size,Nat.le_of_lt (up i hi)])
    have := up i hi
    rw [play.done i hi]
    omega
  -- the first moment with all lights on
  have first : ∀ m, lit turns (w m) n = n → ∃ s, s ≤ m ∧ lit turns (w s) n = n ∧
      ∀ r, r < s → lit turns (w r) n ≠ n := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro h
      by_cases c : ∃ r, r < m ∧ lit turns (w r) n = n
      · obtain ⟨r,a,b⟩ := c
        obtain ⟨s,u,v⟩ := ih r a b
        exact ⟨s,by omega,v⟩
      · exact ⟨m,Nat.le_refl m,h,fun r a b => c ⟨r,a,b⟩⟩
  obtain ⟨s,sk,all,before⟩ := first k atEnd
  have on := lit_all.mp all
  obtain ⟨y,lev⟩ := play.level s sk
  have rise : ∀ i, i < n → w s i+(H-y) = size 0 (turns i++[H]) ∧ y ≤ H := by
    intro i hi
    have a := lev i hi
    have b := climb (Nat.le_of_lt (up i hi)) (Nat.le_of_lt (on i hi)) a.1
    omega
  have short : s+(H-y) ≤ k := by
    have a := near play.beat pos (s := s) (k-s) (by omega)
    rw [Nat.add_sub_cancel' sk,play.done 0 pos] at a
    have := rise 0 pos
    omega
  refine ⟨fun r i => if r ≤ s then w r i else w s i+(r-s),s+(H-y),short,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    simp only [Nat.zero_le,if_true]
    exact play.start i hi
  · intro i hi
    have := rise i hi
    show (if s+(H-y) ≤ s then w (s+(H-y)) i else w s i+(s+(H-y)-s)) = _
    split
    · rename_i c
      have e : s+(H-y) = s := by omega
      rw [e]; omega
    · omega
  · intro r hr
    by_cases c : r ≤ s
    · obtain ⟨z,h⟩ := play.level r (by omega)
      exact ⟨z,fun i hi => by simp only [if_pos c]; exact h i hi⟩
    · refine ⟨y+(r-s),fun i hi => ?_⟩
      simp only [if_neg c]
      have a := rise i hi
      have b := on i hi
      have le : w s i+(r-s) ≤ size 0 (turns i++[H]) := by omega
      have d := climb (Nat.le_of_lt (up i hi)) (by omega) le
      exact ⟨le,by omega⟩
  · intro r hr i hi
    show (if r+1 ≤ s then _ else _) = (if r ≤ s then _ else _)+1 ∨
      (if r ≤ s then _ else _) = (if r+1 ≤ s then _ else _)+1
    by_cases c : r+1 ≤ s
    · rw [if_pos c,if_pos (by omega)]
      exact play.beat r (by omega) i hi
    · rw [if_neg c]
      by_cases d : r ≤ s
      · obtain rfl : r = s := by omega
        rw [if_pos d]; omega
      · rw [if_neg d]; omega
  · intro j i ji _
    show lit turns (fun h => if j ≤ s then w j h else w s h+(j-s)) n ≤
      lit turns (fun h => if i ≤ s then w i h else w s h+(i-s)) n+(n-1)
    have le := lit_le turns (fun i => if j ≤ s then w j i else w s i+(j-s)) n
    by_cases c : s ≤ i
    · have : lit turns (fun h => if i ≤ s then w i h else w s h+(i-s)) n = n := by
        refine lit_all.mpr fun h hh => ?_
        have := on h hh
        show _ < if i ≤ s then w i h else w s h+(i-s)
        split
        · obtain rfl : i = s := by omega
          exact this
        · omega
      omega
    · have e : lit turns (fun h => if j ≤ s then w j h else w s h+(j-s)) n = lit turns (w j) n :=
        lit_congr fun h _ => if_pos (by omega)
      have := before j (by omega)
      omega

end

end LastLight
