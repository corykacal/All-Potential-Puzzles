-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import NestedTracks
/-!
A puzzle in which all lights but one must be lost again before the end.

n followers ride on one bar, each on its own track. In one beat every follower moves one place
along its track, forward or backward, and all of them stay at one height. Each track has a light
that is on while its follower is past the last low turn, so on the final climb. Every follower
starts at the first place of its track and must reach the last one.

* `last_light`. On the n tracks of the note the least possible largest loss is exactly n-1
  lights, for every budget of beats that allows a play at all. Every play has a moment with n-1
  lights on and a later moment with none on. A play exists.
* `all_go_dark`, `exact_loss`. The same for all tracks of this shape, with any heights that leave
  room and any odd numbers of crossings. With one crossing each they are the nested tracks.
* `enough`. For any n tracks that end in a climb, every play can be changed, without more beats,
  into one that never loses more than n-1 lights. So no such puzzle forces a larger loss.
* `finish`. On these tracks the bar is at the top only when all followers are at their ends.

What the definitions mean. `heightAt 0 l t` is the height after t steps along the path that starts
at height 0 and runs straight to the heights in the list l. `Play` is a play of k beats. `Loss`
says that r is the largest drop of the number of lights from some moment to a later one. `family`
is the list of turns of each track, counted from 0, so track i here is track i+1 of the note.

The proof. When the first track is at its first peak, at height H-1, every other follower is on
its final climb. When it is at its last low turn, at height 1, no follower is. The first follower
has to pass both places in this order. For a play to exist, the followers must get through their
crossings together, and the rest is the solution of the nested tracks in NestedTracks.lean.

Not covered: the least number of beats and of single extinctions, the number of shortest routes,
the two marks, and the tabletop mechanism. See research/puzzles/sacrifice.md.
-/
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
structure Play (n H : Nat) (turns : Nat → List Nat) (w : Nat → Nat → Nat) (k : Nat) :
    Prop where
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

/-- The n tracks of the note. Heights run from 0 to 2n+3 and the crossings lie between n+1 and
n+2. -/
abbrev tracks (n : Nat) : Nat → List Nat := family (2*n+3) (n+1) teeth

/-- Both tracks of the table in the note, for n = 2. -/
example : (List.range 22).map (heightAt 0 (tracks 2 0++[7])) =
      (List.range 22).map (heightAt 0 [6,3,4,3,4,1,7]) ∧
    (List.range 16).map (heightAt 0 (tracks 2 1++[7])) =
      (List.range 16).map (heightAt 0 [5,3,4,2,7]) ∧
    (List.range 22).map (heightAt 0 [6,3,4,3,4,1,7]) =
      [0,1,2,3,4,5,6,5,4,3,4,3,4,3,2,1,2,3,4,5,6,7] ∧
    size 0 (tracks 2 0++[7]) = 21 ∧ size 0 (tracks 2 1++[7]) = 15 := by decide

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

theorem lit_congr {p q : Nat → Nat} (h : ∀ i, i < n → p i = q i) :
    lit turns p n = lit turns q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lit]; rw [ih fun i hi => h i (by omega),h n (Nat.lt_succ_self n)]

/-- Places change by at most one in a beat. -/
theorem near (h : ∀ s, s < k → Beat n (w s) (w (s+1))) {i : Nat} (hi : i < n) {s : Nat}
    (r : Nat) :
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

/-! ## The tracks of the note -/

theorem cross_shape (r : List Nat) (q : Nat) : ∀ x y, x = y+1 ∨ y = x+1 →
    size x (cross x y q) = q ∧ final x (cross x y q) = (if q % 2 = 0 then x else y) ∧
    ∀ t, heightAt x (cross x y q++r) t =
      if t < q then (if t % 2 = 0 then x else y)
      else heightAt (if q % 2 = 0 then x else y) r (t-q) := by
  induction q with
  | zero => intro x y _; exact ⟨rfl,rfl,fun t => rfl⟩
  | succ q ih =>
    intro x y h
    obtain ⟨a,b,d⟩ := ih y x (by omega)
    have flip : (if (q+1) % 2 = 0 then x else y) = (if q % 2 = 0 then y else x) := by
      split <;> split <;> omega
    refine ⟨?_,?_,fun t => ?_⟩
    · simp only [cross,size,a]
      split <;> omega
    · rw [flip]; exact b
    · rw [flip]
      simp only [cross,List.cons_append,List.append_eq,heightAt]
      by_cases t0 : t = 0
      · subst t0
        rw [if_pos (Nat.succ_pos q),if_pos (Nat.zero_mod 2)]
        split
        · rw [if_pos (by omega : 0 < y-x)]; rfl
        · rw [if_pos (by omega : 0 < x-y)]; rfl
      obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
      have e : (if x ≤ y then if u+1 < y-x then x+(u+1) else heightAt y (cross y x q++r) (u+1-(y-x))
          else if u+1 < x-y then x-(u+1) else heightAt y (cross y x q++r) (u+1-(x-y))) =
          heightAt y (cross y x q++r) u := by
        split
        · rw [if_neg (by omega)]; congr 1; omega
        · rw [if_neg (by omega)]; congr 1; omega
      rw [e,d u,Nat.add_sub_add_right]
      by_cases c : u < q
      · rw [if_pos c,if_pos (by omega : u+1 < q+1)]
        split <;> split <;> omega
      · rw [if_neg c,if_neg (by omega : ¬ u+1 < q+1)]

/-- The height at place t of a track, written out. Here P is the first peak, B the place where the
crossings begin, c the number of crossings and v the last low turn. -/
def shape (H a v c t : Nat) : Nat :=
  if t < H-v then t
  else if t < 2*(H-v)-(a+1) then 2*(H-v)-t
  else if t < 2*(H-v)-(a+1)+c then (if (t-(2*(H-v)-(a+1))) % 2 = 0 then a+1 else a)
  else if t < 2*(H-v)-(a+1)+c+(a-v) then a-(t-(2*(H-v)-(a+1)+c))
  else if t < 2*(H-v)-(a+1)+c+(a-v)+(H-v) then v+(t-(2*(H-v)-(a+1)+c+(a-v)))
  else H

/-- The place of the last low turn. -/
def trough (H a v c : Nat) : Nat := 2*(H-v)-(a+1)+c+(a-v)

theorem family_shape {H a i : Nat} {q : Nat → Nat} (odd : q i % 2 = 1) (low : i+1 < a)
    (high : a+1+(i+1) < H) :
    size 0 (family H a q i) = trough H a (i+1) (q i) ∧ final 0 (family H a q i) = i+1 ∧
    size 0 (family H a q i++[H]) = trough H a (i+1) (q i)+(H-(i+1)) ∧
    ∀ t, heightAt 0 (family H a q i++[H]) t = shape H a (i+1) (q i) t := by
  obtain ⟨A,B,_⟩ := cross_shape [] (q i) (a+1) a (Or.inl rfl)
  have C := (cross_shape [i+1,H] (q i) (a+1) a (Or.inl rfl)).2.2
  rw [if_neg (by omega)] at B
  have s : size 0 (family H a q i) = trough H a (i+1) (q i) ∧ final 0 (family H a q i) = i+1 := by
    have f : ∀ x (l r : List Nat), final x (l++r) = final (final x l) r := by
      intro x l r
      induction l generalizing x with
      | nil => rfl
      | cons y _ ih => exact ih y
    have g : final 0 ([H-(i+1),a+1]++cross (a+1) a (q i)) = a := by rw [f]; exact B
    constructor
    · rw [family,size_append,size_append,g]
      show size 0 [H-(i+1),a+1]+size (a+1) (cross (a+1) a (q i))+size a [i+1] = _
      rw [A]
      simp only [size,trough]
      rw [if_pos (Nat.zero_le _),if_neg (by omega : ¬ H-(i+1) ≤ a+1),
        if_neg (by omega : ¬ a ≤ i+1)]
      omega
    · rw [family,f]; rfl
  refine ⟨s.1,s.2,?_,fun t => ?_⟩
  · rw [size_append,s.1,s.2]
    simp only [size]
    rw [if_pos (by omega : i+1 ≤ H)]
    omega
  · have e : family H a q i++[H] = (H-(i+1))::(a+1)::(cross (a+1) a (q i)++[i+1,H]) := by
      simp [family]
    rw [e]
    simp only [heightAt,C,shape]
    rw [if_neg (by omega : ¬ q i % 2 = 0),if_pos (Nat.zero_le _),
      if_neg (by omega : ¬ H-(i+1) ≤ a+1),if_neg (by omega : ¬ a ≤ i+1),
      if_pos (by omega : i+1 ≤ H)]
    generalize q i = c at *
    by_cases c1 : t < H-(i+1)
    · rw [if_pos (by omega),if_pos c1,Nat.zero_add]
    rw [if_neg (by omega),if_neg c1]
    by_cases c2 : t < 2*(H-(i+1))-(a+1)
    · rw [if_pos (by omega),if_pos c2]; omega
    rw [if_neg (by omega),if_neg c2]
    have e : t-(H-(i+1)-0)-(H-(i+1)-(a+1)) = t-(2*(H-(i+1))-(a+1)) := by omega
    rw [e]
    by_cases c3 : t < 2*(H-(i+1))-(a+1)+c
    · rw [if_pos (by omega),if_pos c3]
    rw [if_neg (by omega),if_neg c3]
    by_cases c4 : t < 2*(H-(i+1))-(a+1)+c+(a-(i+1))
    · rw [if_pos (by omega),if_pos c4]; omega
    rw [if_neg (by omega),if_neg c4]
    by_cases c5 : t < 2*(H-(i+1))-(a+1)+c+(a-(i+1))+(H-(i+1))
    · rw [if_pos (by omega),if_pos c5]; omega
    rw [if_neg (by omega),if_neg c5]

/-- On a later track the height H-1 occurs on the last climb only. -/
theorem late {H a v c t : Nat} (v2 : 2 ≤ v) (low : v < a) (high : a+1+v < H)
    (h : shape H a v c t = H-1) : trough H a v c < t := by
  simp only [shape] at h
  simp only [trough]
  by_cases c1 : t < H-v
  · rw [if_pos c1] at h; omega
  rw [if_neg c1] at h
  by_cases c2 : t < 2*(H-v)-(a+1)
  · rw [if_pos c2] at h; omega
  rw [if_neg c2] at h
  by_cases c3 : t < 2*(H-v)-(a+1)+c
  · rw [if_pos c3] at h
    split at h <;> omega
  rw [if_neg c3] at h
  by_cases c4 : t < 2*(H-v)-(a+1)+c+(a-v)
  · rw [if_pos c4] at h; omega
  rw [if_neg c4] at h
  split at h <;> omega

/-- On a later track the height 1 occurs on the first climb only. -/
theorem early {H a v c t : Nat} (v2 : 2 ≤ v) (low : v < a) (high : a+1+v < H)
    (h : shape H a v c t = 1) : t ≤ trough H a v c := by
  false_or_by_contra
  simp only [trough] at *
  simp only [shape] at h
  rw [if_neg (by omega : ¬ t < H-v),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)),
    if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c+(a-v))] at h
  split at h <;> omega

/-- The first peak and the last low turn. -/
theorem ends {H a v c : Nat} (v1 : 1 ≤ v) (low : v < a) (high : a+1+v < H) :
    shape H a v c (H-v) = H-v ∧ shape H a v c (trough H a v c) = v ∧ H-v ≤ trough H a v c := by
  refine ⟨?_,?_,by simp only [trough]; omega⟩
  · rw [shape,if_neg (Nat.lt_irrefl _),if_pos (by omega)]; omega
  · generalize e : trough H a v c = t
    simp only [trough] at e
    rw [shape,if_neg (by omega : ¬ t < H-v),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)),
      if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c+(a-v)),
      if_pos (by omega)]
    omega

/-! ## The loss is forced -/

section
variable {n H a : Nat} {q : Nat → Nat} {w : Nat → Nat → Nat} {k : Nat}

/-- A count that changes by one in each beat passes every value between two of its values. -/
theorem passes {f : Nat → Nat} {v : Nat} (s r : Nat) :
    (∀ t, t < s+r → f (t+1) = f t+1 ∨ f t = f (t+1)+1) → f s ≤ v → v ≤ f (s+r) →
    ∃ t, s ≤ t ∧ t ≤ s+r ∧ f t = v := by
  induction r with
  | zero => intro _ a b; exact ⟨s,Nat.le_refl s,Nat.le_refl _,Nat.le_antisymm a b⟩
  | succ r ih =>
    intro h a b
    by_cases c : v ≤ f (s+r)
    · obtain ⟨t,x,y,z⟩ := ih (fun t ht => h t (by omega)) a c
      exact ⟨t,x,by omega,z⟩
    · have := h (s+r) (by omega)
      have e : s+r+1 = s+(r+1) := rfl
      rw [e] at this
      exact ⟨s+(r+1),by omega,Nat.le_refl _,by omega⟩

theorem lit_one {turns : Nat → List Nat} {p : Nat → Nat} (off : p 0 ≤ size 0 (turns 0))
    (on : ∀ i, i < n → size 0 (turns (i+1)) < p (i+1)) : lit turns p (n+1) = n := by
  induction n with
  | zero => simp only [lit]; rw [if_neg (by omega)]
  | succ n ih =>
    show lit turns p (n+1)+_ = n+1
    rw [ih fun i hi => on i (by omega),if_pos (on n (Nat.lt_succ_self n))]

theorem lit_none {turns : Nat → List Nat} {p : Nat → Nat}
    (off : ∀ i, i < n → p i ≤ size 0 (turns i)) :
    lit turns p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lit]
    have := off n (Nat.lt_succ_self n)
    rw [ih fun i hi => off i (by omega),if_neg (by omega)]

/-- **All but one light come on and then every light goes out**, in every play however long. -/
theorem all_go_dark (pos : 0 < n) (odd : ∀ i, i < n → q i % 2 = 1) (low : n+1 ≤ a)
    (high : a+n+2 ≤ H) (play : Play n H (family H a q) w k) :
    ∃ j i, j < i ∧ i ≤ k ∧ lit (family H a q) (w j) n = n-1 ∧ lit (family H a q) (w i) n = 0 := by
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have fam : ∀ i, i < n+1 → _ := fun i hi => family_shape (H:=H) (a:=a) (q:=q) (i:=i) (odd i hi)
    (by omega) (by omega)
  obtain ⟨s0,-,t0,h0⟩ := fam 0 pos
  obtain ⟨e1,e2,e3⟩ := ends (H:=H) (a:=a) (v:=0+1) (c:=q 0) (by omega) (by omega) (by omega)
  have start := play.start 0 pos
  have done := play.done 0 pos
  rw [t0] at done
  clear t0
  have step := fun t (ht : t < k) => play.beat t ht 0 pos
  obtain ⟨j,_,jk,hj⟩ := passes (f := fun s => w s 0) (v := H-(0+1)) 0 k
    (fun t ht => step t (by omega)) (by show w 0 0 ≤ _; omega)
    (by show _ ≤ w (0+k) 0; rw [Nat.zero_add k]; omega)
  change w j 0 = _ at hj
  obtain ⟨i,ji,ik,hi⟩ := passes (f := fun s => w s 0) (v := trough H a (0+1) (q 0)) j (k-j)
    (fun t ht => step t (by omega)) (by show w j 0 ≤ _; omega)
    (by rw [Nat.add_sub_cancel' (by omega : j ≤ k)]; show _ ≤ w k 0; omega)
  change w i 0 = _ at hi
  have one := lit_one (n:=n) (turns := family H a q) (p := w j) (by rw [s0,hj]; exact e3) (by
    intro m hm
    obtain ⟨y,lev⟩ := play.level j (by omega)
    have y0 := (lev 0 pos).2
    have y1 := (lev (m+1) (by omega)).2
    obtain ⟨s1,-,-,h1⟩ := fam (m+1) (by omega)
    rw [h0,hj,e1] at y0
    rw [h1,← y0] at y1
    rw [s1]
    exact late (by omega) (by omega) (by omega) y1)
  have none := lit_none (n:=n+1) (turns := family H a q) (p := w i) (by
    intro m hm
    obtain ⟨y,lev⟩ := play.level i (by omega)
    have y0 := (lev 0 pos).2
    have y1 := (lev m hm).2
    obtain ⟨s1,-,-,h1⟩ := fam m hm
    rw [s1]
    by_cases m0 : m = 0
    · subst m0; rw [hi]; exact Nat.le_refl _
    rw [h0,hi,e2] at y0
    rw [h1,← y0] at y1
    exact early (by omega) (by omega) (by omega) y1)
  refine ⟨j,i,?_,by omega,one,none⟩
  rcases Nat.lt_or_eq_of_le ji with h|rfl
  · exact h
  · rw [hj] at hi
    rw [← hi,e1] at e2
    omega

end

/-! ## A play exists

Without the crossings the tracks are those of NestedTracks.lean with three runs each. A play there
becomes a play here if each beat between the heights a and a+1 is replaced by an odd number of
beats in which every follower gets through its own crossings. -/

section
variable {H a v c t y : Nat}

theorem shape_up (h : t < H-v) : shape H a v c t = t := if_pos h

theorem shape_down (lo : H-v ≤ t) (hi : t < 2*(H-v)-(a+1))
    (e : t+y = 2*(H-v)) : shape H a v c t = y := by
  rw [shape,if_neg (by omega),if_pos hi]; omega

theorem shape_cross (high : a+1+v < H) {j : Nat} (h : j < c) (e : t = 2*(H-v)-(a+1)+j) :
    shape H a v c t = if j % 2 = 0 then a+1 else a := by
  have : t-(2*(H-v)-(a+1)) = j := by omega
  rw [shape,if_neg (by omega : ¬ t < H-v),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)),
    if_pos (by omega),this]

theorem shape_low (high : a+1+v < H) (v1 : v < y) (ya : y ≤ a)
    (e : t+y = 2*(H-v)-(a+1)+c+a) : shape H a v c t = y := by
  rw [shape,if_neg (by omega : ¬ t < H-v),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)),
    if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c),if_pos (by omega)]
  omega

theorem shape_last (high : a+1+v < H) (low : v < a) (v1 : v ≤ y) (yH : y ≤ H)
    (e : t+v = trough H a v c+y) : shape H a v c t = y := by
  simp only [trough] at e
  rw [shape,if_neg (by omega : ¬ t < H-v),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)),
    if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c),if_neg (by omega : ¬ t < 2*(H-v)-(a+1)+c+(a-v))]
  split <;> omega

end

/-- The place t of a track with three runs, moved to the track with c crossings. -/
def wide (H a v c t : Nat) : Nat := if t < 2*(H-v)-a then t else t+(c-1)

theorem wide_height {H a i c t : Nat} (c1 : 1 ≤ c) (low : i+1 < a) (high : a+1+(i+1) < H)
    (ht : t ≤ NestedTracks.last H i 1) :
    shape H a (i+1) c (wide H a (i+1) c t) = NestedTracks.height H i 1 t ∧
    wide H a (i+1) c t ≤ trough H a (i+1) c+(H-(i+1)) := by
  obtain ⟨r,hr,on,lo,hi,top⟩ := NestedTracks.run_of (by omega) ht
  generalize NestedTracks.height H i 1 t = y at *
  have small : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases small with rfl|rfl|rfl
  · have ty : t = y := by rcases on with on|on <;> omega
    clear on hr ht
    subst ty
    rw [wide,if_pos (by omega)]
    refine ⟨?_,by simp only [trough]; omega⟩
    by_cases p : t < H-(i+1)
    · exact shape_up p
    · exact shape_down (by omega) (by omega) (by omega)
  · have ty : t+y = 2*(H-(i+1)) := by rcases on with on|on <;> omega
    have v1 : i+1 ≤ y := by omega
    have v2 : y+(i+1) ≤ H := by omega
    clear on hr ht lo hi
    by_cases c0 : t < 2*(H-(i+1))-a
    · rw [wide,if_pos c0]
      refine ⟨?_,by simp only [trough]; omega⟩
      by_cases b : t < 2*(H-(i+1))-(a+1)
      · exact shape_down (by omega) b ty
      · rw [shape_cross (j:=0) high (by omega) (by omega),if_pos rfl]; omega
    · rw [wide,if_neg c0]
      refine ⟨?_,by simp only [trough]; omega⟩
      by_cases b : i+1 < y
      · exact shape_low high b (by omega) (by omega)
      · exact shape_last high low v1 top (by simp only [trough]; omega)
  · have ty : t+2*(i+1) = y+2*(H-(i+1)) := by rcases on with on|on <;> omega
    have v1 : i+1 ≤ y := by omega
    clear on hr ht lo hi
    rw [wide,if_neg (by omega)]
    exact ⟨shape_last high low v1 top (by simp only [trough]; omega),by simp only [trough]; omega⟩

/-- Places of the three-run track around the crossings have these heights. -/
theorem near_cross {H a i t : Nat} (low : i+1 < a) (high : a+1+(i+1) < H) :
    (t = 2*(H-(i+1))-(a+1) → NestedTracks.height H i 1 t = a+1) ∧
    (t = 2*(H-(i+1))-a → NestedTracks.height H i 1 t = a) := by
  constructor <;> intro e <;>
    exact NestedTracks.height_of (r:=1) (by omega) (by omega) (Or.inr (by omega)) (by omega)
      (by omega) (by omega)

/-- One follower at heights next to each other. In m beats, m odd and not below the number of
crossings, it gets from the one place to the other, and its height alternates. -/
theorem zigzag {H a i c m t u y z : Nat} (codd : c % 2 = 1) (modd : m % 2 = 1) (cm : c ≤ m)
    (low : i+1 < a) (high : a+1+(i+1) < H)
    (ht : t ≤ NestedTracks.last H i 1) (hu : u ≤ NestedTracks.last H i 1)
    (hy : NestedTracks.height H i 1 t = y) (hz : NestedTracks.height H i 1 u = z)
    (tu : u = t+1 ∨ t = u+1) (yz : y = a ∧ z = a+1 ∨ y = a+1 ∧ z = a) :
    ∃ g : Nat → Nat, g 0 = wide H a (i+1) c t ∧ g m = wide H a (i+1) c u ∧
      (∀ s, s < m → g (s+1) = g s+1 ∨ g s = g (s+1)+1) ∧
      ∀ s, s ≤ m → g s ≤ trough H a (i+1) c+(H-(i+1)) ∧
        shape H a (i+1) c (g s) = if s % 2 = 0 then y else z := by
  have T := wide_height (c:=c) (by omega) low high ht
  have V := wide_height (c:=c) (by omega) low high hu
  rw [hy] at T
  rw [hz] at V
  have nt := near_cross (t:=t) low high
  have nu := near_cross (t:=u) low high
  rw [hy] at nt
  rw [hz] at nu
  by_cases easy : wide H a (i+1) c u = wide H a (i+1) c t+1 ∨
      wide H a (i+1) c t = wide H a (i+1) c u+1
  · generalize wide H a (i+1) c t = t' at *
    generalize wide H a (i+1) c u = u' at *
    refine ⟨fun s => if s % 2 = 0 then t' else u',rfl,if_neg (by omega),fun s _ => ?_,fun s _ => ?_⟩
    · by_cases e : s % 2 = 0
      · simp only [if_pos e,if_neg (by omega : ¬ (s+1) % 2 = 0)]; omega
      · simp only [if_neg e,if_pos (by omega : (s+1) % 2 = 0)]; omega
    · by_cases e : s % 2 = 0
      · simp only [if_pos e]; exact ⟨T.2,T.1⟩
      · simp only [if_neg e]; exact ⟨V.2,V.1⟩
  have top : ∀ j, j ≤ c → 2*(H-(i+1))-(a+1)+j ≤ trough H a (i+1) c+(H-(i+1)) ∧
      shape H a (i+1) c (2*(H-(i+1))-(a+1)+j) = if j % 2 = 0 then a+1 else a := by
    intro j hj
    refine ⟨by simp only [trough]; omega,?_⟩
    rcases Nat.lt_or_eq_of_le hj with h|rfl
    · exact shape_cross high h rfl
    · rw [if_neg (by omega)]
      exact shape_low high (by omega) (Nat.le_refl a) (by omega)
  clear T V
  simp only [wide] at easy ⊢
  rcases tu with rfl|rfl
  · have e : t = 2*(H-(i+1))-(a+1) := by
      by_cases a1 : t < 2*(H-(i+1))-a
      · rw [if_pos a1] at easy
        by_cases a2 : t+1 < 2*(H-(i+1))-a
        · rw [if_pos a2] at easy; omega
        · omega
      · rw [if_neg a1,if_neg (by omega)] at easy; omega
    have y1 := nt.1 e
    have z1 : z = a := by omega
    generalize hB : 2*(H-(i+1))-(a+1) = B at *
    rw [if_pos (by omega),if_neg (by omega)]
    refine ⟨fun s => if s < m-c then B+s%2 else B+(s-(m-c)),?_,?_,fun s _ => ?_,fun s _ => ?_⟩
    · show (if 0 < m-c then _ else _) = _
      split <;> omega
    · show (if m < m-c then _ else _) = _
      split <;> omega
    · show (if s+1 < m-c then _ else _) = (if s < m-c then _ else _)+1 ∨
        (if s < m-c then _ else _) = (if s+1 < m-c then _ else _)+1
      split <;> split <;> omega
    · show (if s < m-c then _ else _) ≤ _ ∧ shape H a (i+1) c (if s < m-c then _ else _) = _
      subst y1 z1
      split
      · have := top (s%2) (by omega)
        rw [Nat.mod_mod] at this
        exact this
      · have := top (s-(m-c)) (by omega)
        have e : (s-(m-c)) % 2 = s % 2 := by omega
        rw [e] at this
        exact this
  · have e : u = 2*(H-(i+1))-(a+1) := by
      by_cases a1 : u < 2*(H-(i+1))-a
      · rw [if_pos a1] at easy
        by_cases a2 : u+1 < 2*(H-(i+1))-a
        · rw [if_pos a2] at easy; omega
        · omega
      · rw [if_neg a1,if_neg (by omega)] at easy; omega
    have z1 := nu.1 e
    have y1 : y = a := by omega
    generalize hB : 2*(H-(i+1))-(a+1) = B at *
    rw [if_neg (by omega),if_pos (by omega)]
    refine ⟨fun s => if s < m-c then B+(c-s%2) else B+(c-(s-(m-c))),?_,?_,fun s hs => ?_,
      fun s _ => ?_⟩
    · show (if 0 < m-c then _ else _) = _
      split <;> omega
    · show (if m < m-c then _ else _) = _
      split <;> omega
    · show (if s+1 < m-c then _ else _) = (if s < m-c then _ else _)+1 ∨
        (if s < m-c then _ else _) = (if s+1 < m-c then _ else _)+1
      split <;> split <;> omega
    · show (if s < m-c then _ else _) ≤ _ ∧ shape H a (i+1) c (if s < m-c then _ else _) = _
      subst y1 z1
      have flip : ∀ j, j % 2 = (s+1) % 2 → (if j % 2 = 0 then y+1 else y) = if s % 2 = 0 then y else y+1 := by
        intro j h
        split <;> split <;> omega
      split
      · have := top (c-s%2) (by omega)
        rw [flip _ (by omega)] at this
        exact this
      · have := top (c-(s-(m-c))) (by omega)
        rw [flip _ (by omega)] at this
        exact this

section
variable {n H a : Nat} {turns : Nat → List Nat}

/-- Some number of legal beats leads from the places p to the places q. -/
def Way (n H : Nat) (turns : Nat → List Nat) (p q : Nat → Nat) : Prop :=
  ∃ (k : Nat) (w : Nat → Nat → Nat), (∀ i, i < n → w 0 i = p i) ∧ (∀ i, i < n → w k i = q i) ∧
    (∀ s, s ≤ k → ∃ y, Level n H turns (w s) y) ∧ ∀ s, s < k → Beat n (w s) (w (s+1))

theorem Way.trans {p q r : Nat → Nat} (x : Way n H turns p q) (y : Way n H turns q r) :
    Way n H turns p r := by
  obtain ⟨k,w,a1,a2,a3,a4⟩ := x
  obtain ⟨m,v,b1,b2,b3,b4⟩ := y
  have same : ∀ i, i < n → w k i = v 0 i := fun i hi => (a2 i hi).trans (b1 i hi).symm
  refine ⟨k+m,fun s => if s ≤ k then w s else v (s-k),fun i hi => ?_,fun i hi => ?_,
    fun s hs => ?_,fun s hs i hi => ?_⟩
  · show (if 0 ≤ k then w 0 else _) i = _
    rw [if_pos (Nat.zero_le _)]; exact a1 i hi
  · show (if k+m ≤ k then w (k+m) else v (k+m-k)) i = _
    by_cases c : m = 0
    · subst c
      rw [Nat.add_zero,if_pos (Nat.le_refl k),← b2 i hi]
      exact same i hi
    · rw [if_neg (by omega),Nat.add_sub_cancel_left]; exact b2 i hi
  · show ∃ y, Level n H turns (if s ≤ k then w s else v (s-k)) y
    split
    · exact a3 s ‹_›
    · exact b3 _ (by omega)
  · show (if s+1 ≤ k then w (s+1) else v (s+1-k)) i = (if s ≤ k then w s else v (s-k)) i+1 ∨
      (if s ≤ k then w s else v (s-k)) i = (if s+1 ≤ k then w (s+1) else v (s+1-k)) i+1
    by_cases c : s+1 ≤ k
    · rw [if_pos c,if_pos (by omega)]; exact a4 s c i hi
    · rw [if_neg c]
      by_cases d : s = k
      · subst d
        rw [if_pos (Nat.le_refl s),same i hi,Nat.add_sub_cancel_left]
        exact b4 0 (by omega) i hi
      · rw [if_neg (by omega)]
        have := b4 (s-k) (by omega) i hi
        rwa [show s-k+1 = s+1-k by omega] at this

/-- An odd number that is not below any of the first n numbers of crossings. -/
theorem big_odd (q : Nat → Nat) : ∀ n, ∃ m, m % 2 = 1 ∧ ∀ i, i < n → q i ≤ m
  | 0 => ⟨1,rfl,fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n+1 => by
    obtain ⟨m,a,b⟩ := big_odd q n
    refine ⟨m+2*q n,by omega,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · have := b i h; omega
    · omega

abbrev three : Nat → Nat := fun _ => 1

/-- All followers moved to the tracks with crossings. -/
def widen (H a : Nat) (q p : Nat → Nat) (i : Nat) : Nat := wide H a (i+1) (q i) (p i)

variable {q : Nat → Nat}

theorem widen_level (odd : ∀ i, i < n → q i % 2 = 1) (low : n+1 ≤ a) (high : a+n+2 ≤ H)
    {p : Nat → Nat} {y : Nat} (h : NestedTracks.At n H three p y) :
    Level n H (family H a q) (widen H a q p) y := by
  intro i hi
  have o := odd i hi
  obtain ⟨_,_,t,s⟩ := family_shape (q:=q) o (by omega : i+1 < a) (by omega : a+1+(i+1) < H)
  obtain ⟨l,e⟩ := h.2 i hi
  have := wide_height (c := q i) (by omega) (by omega : i+1 < a) (by omega : a+1+(i+1) < H) l
  rw [t,s]
  exact ⟨this.2,this.1.trans e⟩

/-- One beat of the tracks with three runs becomes a play on the tracks with crossings. -/
theorem widen_move (odd : ∀ i, i < n → q i % 2 = 1) (low : n+1 ≤ a) (high : a+n+2 ≤ H)
    {p r : Nat → Nat} {y z : Nat} (m : NestedTracks.Move n H three p y r z) :
    Way n H (family H a q) (widen H a q p) (widen H a q r) := by
  obtain ⟨hp,hr,_,near⟩ := m
  by_cases band : y = a ∧ z = a+1 ∨ y = a+1 ∧ z = a
  · obtain ⟨M,modd,big⟩ := big_odd q n
    have each : ∀ i, ∃ g : Nat → Nat, i < n → g 0 = widen H a q p i ∧ g M = widen H a q r i ∧
        (∀ s, s < M → g (s+1) = g s+1 ∨ g s = g (s+1)+1) ∧
        ∀ s, s ≤ M → g s ≤ trough H a (i+1) (q i)+(H-(i+1)) ∧
          shape H a (i+1) (q i) (g s) = if s % 2 = 0 then y else z := by
      intro i
      by_cases hi : i < n
      · obtain ⟨g,h⟩ := zigzag (odd i hi) modd (big i hi) (by omega : i+1 < a)
          (by omega : a+1+(i+1) < H) (hp.2 i hi).1 (hr.2 i hi).1 (hp.2 i hi).2 (hr.2 i hi).2
          (near i hi) band
        exact ⟨g,fun _ => h⟩
      · exact ⟨fun _ => 0,fun h => absurd h hi⟩
    refine ⟨M,fun s i => Classical.choose (each i) s,fun i hi => (Classical.choose_spec (each i) hi).1,
      fun i hi => (Classical.choose_spec (each i) hi).2.1,fun s hs => ?_,
      fun s hs i hi => (Classical.choose_spec (each i) hi).2.2.1 s hs⟩
    refine ⟨if s % 2 = 0 then y else z,fun i hi => ?_⟩
    obtain ⟨_,_,t,sh⟩ := family_shape (q:=q) (odd i hi) (by omega : i+1 < a)
      (by omega : a+1+(i+1) < H)
    rw [t,sh]
    exact (Classical.choose_spec (each i) hi).2.2.2 s hs
  · refine ⟨1,fun s => if s = 0 then widen H a q p else widen H a q r,fun i _ => rfl,fun i _ => rfl,
      fun s _ => ?_,fun s hs i hi => ?_⟩
    · show ∃ y, Level n H _ (if s = 0 then _ else _) y
      split
      · exact ⟨y,widen_level odd low high hp⟩
      · exact ⟨z,widen_level odd low high hr⟩
    · obtain rfl : s = 0 := by omega
      show widen H a q r i = widen H a q p i+1 ∨ widen H a q p i = widen H a q r i+1
      have a1 := near_cross (t := p i) (by omega : i+1 < a) (by omega : a+1+(i+1) < H)
      have a2 := near_cross (t := r i) (by omega : i+1 < a) (by omega : a+1+(i+1) < H)
      have b1 := (hp.2 i hi).2
      have b2 := (hr.2 i hi).2
      change NestedTracks.height H i 1 (p i) = y at b1
      change NestedTracks.height H i 1 (r i) = z at b2
      rw [b1] at a1
      rw [b2] at a2
      have := near i hi
      simp only [widen,wide]
      split <;> split <;> omega

/-- **The tracks can be solved.** -/
theorem solvable (pos : 0 < n) (odd : ∀ i, i < n → q i % 2 = 1) (low : n+1 ≤ a)
    (high : a+n+2 ≤ H) : ∃ w k, Play n H (family H a q) w k := by
  have route := (NestedTracks.shortest (H:=H) three pos (by omega)).1
  have all : ∀ k p r y, NestedTracks.At n H three p y → NestedTracks.Route n H three k p r →
      Way n H (family H a q) (widen H a q p) (widen H a q r) := by
    intro k
    induction k with
    | zero =>
      intro p r y h e
      refine ⟨0,fun _ => widen H a q p,fun i _ => rfl,fun i hi => ?_,
        fun s _ => ⟨y,widen_level odd low high h⟩,fun s hs => absurd hs (Nat.not_lt_zero s)⟩
      show wide _ _ _ _ _ = wide _ _ _ _ _
      rw [e i hi]
    | succ k ih =>
      intro p r y _ e
      obtain ⟨m,_,z,mv,e⟩ := e
      exact (widen_move odd low high mv).trans (ih m r z mv.2.1 e)
  obtain ⟨k,w,b0,b1,b2,b3⟩ := all _ _ _ 0 (NestedTracks.all_zero (by omega)) route
  refine ⟨w,k,fun i hi => ?_,fun i hi => ?_,b2,b3⟩
  · rw [b0 i hi]
    exact if_pos (by show 0 < _; omega)
  · have o := odd i hi
    obtain ⟨_,_,t,_⟩ := family_shape (q:=q) o (by omega : i+1 < a) (by omega : a+1+(i+1) < H)
    rw [b1 i hi,t]
    show wide H a (i+1) (q i) (H+2*1*(H-2-2*i)) = _
    simp only [wide,trough]
    rw [if_neg (by omega)]
    omega

/-- The bar reaches the height H only when every follower is at its last place. -/
theorem finish (odd : ∀ i, i < n → q i % 2 = 1) (low : n+1 ≤ a) (high : a+n+2 ≤ H)
    {p : Nat → Nat} (h : Level n H (family H a q) p H) :
    ∀ i, i < n → p i = size 0 (family H a q i++[H]) := by
  intro i hi
  have l := h i hi
  obtain ⟨_,_,t,sh⟩ := family_shape (q:=q) (odd i hi) (by omega : i+1 < a) (by omega : a+1+(i+1) < H)
  rw [sh,t] at l
  rw [t]
  obtain ⟨l,e⟩ := l
  generalize p i = u at *
  simp only [trough] at *
  simp only [shape] at e
  split at e
  · omega
  split at e
  · omega
  split at e
  · split at e <;> omega
  split at e
  · omega
  split at e <;> omega

/-! ## The exact loss -/

/-- **Exactly n-1 lights, for all tracks of this shape and every budget.** -/
theorem exact_loss (pos : 0 < n) (odd : ∀ i, i < n → q i % 2 = 1) (low : n+1 ≤ a)
    (high : a+n+2 ≤ H) :
    (∃ w k, Play n H (family H a q) w k) ∧
    (∀ w k r, Play n H (family H a q) w k → Loss n (family H a q) w k r → n-1 ≤ r) ∧
    ∀ w k, Play n H (family H a q) w k →
      ∃ w' k', k' ≤ k ∧ Play n H (family H a q) w' k' ∧ Loss n (family H a q) w' k' (n-1) := by
  refine ⟨solvable pos odd low high,fun w k r play loss => ?_,fun w k play => ?_⟩
  · obtain ⟨j,i,ji,ik,x,y⟩ := all_go_dark pos odd low high play
    have := loss.2 j i (Nat.le_of_lt ji) ik
    omega
  · obtain ⟨w',k',le,play',most⟩ := enough pos (fun i hi => by
      rw [(family_shape (q:=q) (odd i hi) (by omega : i+1 < a) (by omega : a+1+(i+1) < H)).2.1]
      omega) play
    obtain ⟨j,i,ji,ik,x,y⟩ := all_go_dark pos odd low high play'
    exact ⟨w',k',le,play',⟨j,i,Nat.le_of_lt ji,ik,by omega⟩,most⟩

/-- **Last Light.** Take the n tracks of the note. They can be solved. Every play, however long,
has a moment with exactly n-1 lights on and a later moment with none on. For every budget of
beats that allows a play at all, some play within the budget has largest loss n-1 and none has a
smaller one. -/
theorem last_light (pos : 0 < n) :
    (∃ w k, Play n (2*n+3) (tracks n) w k) ∧
    (∀ w k, Play n (2*n+3) (tracks n) w k →
      ∃ j i, j < i ∧ i ≤ k ∧ lit (tracks n) (w j) n = n-1 ∧ lit (tracks n) (w i) n = 0) ∧
    ∀ K, (∃ w k, k ≤ K ∧ Play n (2*n+3) (tracks n) w k) →
      (∃ w k, k ≤ K ∧ Play n (2*n+3) (tracks n) w k ∧ Loss n (tracks n) w k (n-1)) ∧
      ∀ w k r, k ≤ K → Play n (2*n+3) (tracks n) w k → Loss n (tracks n) w k r → n-1 ≤ r := by
  have odd : ∀ i, i < n → teeth i % 2 = 1 := by
    intro i _; simp only [teeth]; split <;> rfl
  obtain ⟨x,y,z⟩ := exact_loss pos odd (Nat.le_refl (n+1)) (by omega : n+1+n+2 ≤ 2*n+3)
  refine ⟨x,fun w k p => all_go_dark pos odd (Nat.le_refl _) (by omega) p,fun K h => ⟨?_,?_⟩⟩
  · obtain ⟨w,k,le,p⟩ := h
    obtain ⟨w',k',le',p',l⟩ := z w k p
    exact ⟨w',k',by omega,p',l⟩
  · exact fun w k r _ p l => y w k r p l

/-! ## The solution card of the note -/

/-- Repeat a pair of signs. True advances the place on its own track and false takes it back. -/
def rep (k : Nat) (a b : Bool) : List (Bool × Bool) := List.replicate k (a,b)

/-- The plain route of the note for n = 2, with the first track first. -/
def card : List (Bool × Bool) :=
  rep 5 true true++rep 2 false true++rep 1 true true++rep 2 false true++rep 4 true true++
  rep 3 true false++rep 1 true true++rep 1 true false++rep 1 true true++rep 2 true false++
  rep 1 false false++rep 3 false false++rep 1 false true++rep 1 false false++rep 1 false false++
  rep 2 true false++rep 1 true true++rep 1 true false++rep 1 true true++rep 3 true false++
  rep 4 true true++rep 2 false true++rep 1 true true++rep 2 false true++rep 5 true true

/-- The pairs of places along a list of signs. -/
def along : Nat → Nat → List (Bool × Bool) → List (Nat × Nat)
  | x, y, [] => [(x,y)]
  | x, y, (a,b)::l =>
    (x,y)::along (if a then x+1 else x-1) (if b then y+1 else y-1) l

/-- The printed route has 51 beats, keeps both followers at one height, ends at the last places
21 and 15. The last low turn of the second track is place 10, so its light comes on at beat 11 and
goes out at beat 22, as the note says. -/
example : card.length = 51 ∧ (along 0 0 card).getLast? = some (21,15) ∧
    ((along 0 0 card).all fun p => heightAt 0 [6,3,4,3,4,1,7] p.1 == heightAt 0 [5,3,4,2,7] p.2) ∧
    (along 0 0 card)[10]? = some (2,10) ∧ (along 0 0 card)[11]? = some (3,11) ∧
    (along 0 0 card)[21]? = some (13,11) ∧ (along 0 0 card)[22]? = some (14,10) := by decide

end

end LastLight
