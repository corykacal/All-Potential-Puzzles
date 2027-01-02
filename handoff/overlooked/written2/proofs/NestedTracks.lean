-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
How long can n simple tracks on one bar make the shortest escape?

Every track is a path that climbs from height 0 to height H by unit steps and
turns a few times on the way. All followers share one bar. In one beat each
follower moves one place along its own track, forward or backward, and the bar
rises or falls by one. Everyone starts at the bottom and must reach the top.

Track i, counted from 0, turns at height H-1-i and at height i+1, c i times
each, and then climbs to H. For n tracks with H at least 2n+1:

* `shortest`. The shortest escape takes exactly `length n H c` beats.
* `length_eq`. This is 2(P_0+...+P_(n-1)) + (H-2n) P_n beats, where P_j is the
  product of the run counts 2(c i)+1 of the first j tracks.
* `three_runs`. With three runs on every track and H = 2n+1 it is 2*3^n - 1.

The proof gives each position a rank. A beat changes the rank by one and from
every position below the top some beat raises it.

Not covered: that no other tracks with as many turns take longer, the number
of runs of the bar, and slots and pins with clearance. See
research/travel/height_bounds.md.
-/
set_option autoImplicit false
namespace NestedTracks

/-! ## Tracks -/

/-- The height of place t on track i. Run number r is the part of the track
between two turns that holds place t. Even runs climb and odd runs descend. -/
def height (H i c t : Nat) : Nat :=
  let r := min ((t-(i+1))/(H-2-2*i)) (2*c)
  if r % 2 = 0 then t-r*(H-2-2*i) else H+r*(H-2-2*i)-t

/-- The last place of track i. -/
def last (H i c : Nat) : Nat := H+2*c*(H-2-2*i)

/-- Two tracks for H = 5 with three runs each, written out. -/
example : (List.range (last 5 0 1+1)).map (height 5 0 1) = [0,1,2,3,4,3,2,1,2,3,4,5] ∧
    (List.range (last 5 1 1+1)).map (height 5 1 1) = [0,1,2,3,2,3,4,5] := by decide

/-- All followers of the first n tracks are at height y. -/
def At (n H : Nat) (c p : Nat → Nat) (y : Nat) : Prop :=
  y ≤ H ∧ ∀ i, i < n → p i ≤ last H i (c i) ∧ height H i (c i) (p i) = y

/-- One beat from the places p at height y to the places q at height z. -/
def Move (n H : Nat) (c p : Nat → Nat) (y : Nat) (q : Nat → Nat) (z : Nat) : Prop :=
  At n H c p y ∧ At n H c q z ∧ (z = y+1 ∨ y = z+1) ∧
    ∀ i, i < n → q i = p i+1 ∨ p i = q i+1

/-- k beats lead from p to q. -/
def Route (n H : Nat) (c : Nat → Nat) : Nat → (Nat → Nat) → (Nat → Nat) → Prop
  | 0, p, q => ∀ i, i < n → p i = q i
  | k+1, p, q => ∃ m y z, Move n H c p y m z ∧ Route n H c k m q

/-- The number of beats: two for the ends and one inner puzzle for each run of
the outer track. -/
def length : Nat → Nat → (Nat → Nat) → Nat
  | 0, H, _ => H
  | n+1, H, c => 2+(2*c 0+1)*length n (H-2) (fun i => c (i+1))

/-! ## The runs of one track -/

/-- Place t at height y lies on run r of a track with runs of length D. -/
def On (H D r t y : Nat) : Prop := r % 2 = 0 ∧ t = y+r*D ∨ r % 2 = 1 ∧ t+y = H+r*D

theorem height_of {H i c r t y : Nat} (big : 2*i+3 ≤ H) (hr : r ≤ 2*c) (on : On H (H-2-2*i) r t y)
    (lo : i+1 ≤ y ∨ r = 0) (hi : y+(i+1) ≤ H ∨ r = 2*c) (top : y ≤ H) : height H i c t = y := by
  generalize hD : H-2-2*i = D at on
  have pos : 0 < D := by omega
  have whole : ∀ q, q ≤ 2*c → q*D+(i+1) ≤ t ∨ q = 0 → t < (q+1)*D+(i+1) ∨ q = 2*c →
      (q % 2 = 0 → t-q*D = y) → (q % 2 = 1 → H+q*D-t = y) → height H i c t = y := by
    intro q hq a b even odd
    have e : min ((t-(i+1))/D) (2*c) = q := by
      have low : q ≤ (t-(i+1))/D := by
        rcases a with a|a
        · exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
        · exact a ▸ Nat.zero_le _
      rcases b with b|b
      · have : (t-(i+1))/D < q+1 := by
          refine (Nat.div_lt_iff_lt_mul pos).mpr ?_
          have : 0 < (q+1)*D := Nat.mul_pos (by omega) pos
          omega
        omega
      · omega
    simp only [height,hD,e]
    split
    · exact even (by omega)
    · exact odd (by omega)
  have next := Nat.succ_mul r D
  rw [Nat.succ_eq_add_one] at next
  by_cases bend : t < (r+1)*D+(i+1) ∨ r = 2*c
  · refine whole r hr ?_ bend (fun h => ?_) (fun h => ?_)
    · rcases on with on|on <;> rcases lo with lo|lo <;> omega
    · rcases on with on|on <;> omega
    · rcases on with on|on <;> omega
  have next2 := Nat.succ_mul (r+1) D
  rw [Nat.succ_eq_add_one] at next2
  refine whole (r+1) (by omega) (Or.inl (by omega)) (Or.inl ?_) (fun h => ?_) (fun h => ?_)
  · rcases on with on|on <;> omega
  · rcases on with on|on <;> omega
  · rcases on with on|on <;> omega

theorem run_of {H i c t : Nat} (big : 2*i+3 ≤ H) (ht : t ≤ last H i c) :
    ∃ r, r ≤ 2*c ∧ On H (H-2-2*i) r t (height H i c t) ∧
      (i+1 ≤ height H i c t ∨ r = 0) ∧ (height H i c t+(i+1) ≤ H ∨ r = 2*c) ∧
      height H i c t ≤ H := by
  simp only [last] at ht
  generalize hD : H-2-2*i = D at ht
  have pos : 0 < D := by omega
  refine ⟨min ((t-(i+1))/D) (2*c),Nat.min_le_right _ _,?_⟩
  have dm := Nat.div_add_mod (t-(i+1)) D
  have ml := Nat.mod_lt (t-(i+1)) pos
  rw [Nat.mul_comm] at dm
  simp only [height,hD]
  generalize (t-(i+1))/D = q at dm
  generalize (t-(i+1))%D = s at dm ml
  by_cases h : q ≤ 2*c
  · rw [Nat.min_eq_left h]
    have zero : q = 0 ∨ i+1 ≤ t := by
      by_cases z : q = 0
      · exact Or.inl z
      have := Nat.mul_pos (Nat.pos_of_ne_zero z) pos
      omega
    have z : q = 0 → q*D = 0 := by rintro rfl; exact Nat.zero_mul _
    split
    · simp only [On]; omega
    · simp only [On]; omega
  · rw [Nat.min_eq_right (by omega)]
    have more : (2*c+1)*D ≤ q*D := Nat.mul_le_mul_right _ (by omega)
    have := Nat.succ_mul (2*c) D
    rw [Nat.succ_eq_add_one] at this
    rw [if_pos (by omega)]
    simp only [On,or_true,true_and]
    generalize 2*c*D = M at *
    generalize (2*c+1)*D = N at *
    generalize q*D = Q at *
    exact ⟨Or.inl ⟨by omega,by omega⟩,Or.inl (by omega),by omega⟩

theorem bottom {H i c t : Nat} (big : 2*i+3 ≤ H) (ht : t ≤ last H i c) (h : height H i c t = 0) :
    t = 0 := by
  obtain ⟨r,_,on,a,_,_⟩ := run_of big ht
  rw [h] at on a
  have r0 : r = 0 := by omega
  subst r0
  rcases on with on|on <;> omega

theorem top {H i c t : Nat} (big : 2*i+3 ≤ H) (ht : t ≤ last H i c) (h : height H i c t = H) :
    t = last H i c := by
  obtain ⟨r,_,on,_,a,_⟩ := run_of big ht
  rw [h] at on a
  have r0 : r = 2*c := by omega
  subst r0
  simp only [last]
  rcases on with on|on <;> omega

theorem height_first {H i c : Nat} (big : 2*i+3 ≤ H) : height H i c 1 = 1 :=
  height_of big (Nat.zero_le _) (Or.inl ⟨rfl,by omega⟩) (Or.inr rfl) (Or.inl (by omega)) (by omega)

theorem height_zero {H i c : Nat} (big : 2*i+3 ≤ H) : height H i c 0 = 0 :=
  height_of big (Nat.zero_le _) (Or.inl ⟨rfl,by omega⟩) (Or.inr rfl) (Or.inl (by omega)) (by omega)

theorem height_last {H i c : Nat} (big : 2*i+3 ≤ H) : height H i c (last H i c) = H :=
  height_of big (Nat.le_refl _) (Or.inl ⟨by omega,rfl⟩) (Or.inl (by omega)) (Or.inr rfl)
    (Nat.le_refl _)

theorem height_before {H i c : Nat} (big : 2*i+3 ≤ H) :
    height H i c (last H i c-1) = H-1 :=
  height_of big (Nat.le_refl _) (Or.inl ⟨by omega,by simp only [last]; omega⟩) (Or.inl (by omega))
    (Or.inr rfl) (by omega)

/-- An inner track, without its first and last step, is a track of the smaller
puzzle. -/
theorem inner_height {H i c t : Nat} (big : 2*(i+1)+3 ≤ H) (ht : t ≤ last (H-2) i c) :
    height H (i+1) c (t+1) = height (H-2) i c t+1 := by
  obtain ⟨r,hr,on,a,b,top⟩ := run_of (by omega) ht
  have e : H-2-2-2*i = H-2-2*(i+1) := by omega
  rw [e] at on
  refine height_of big hr ?_ (by omega) (by omega) (by omega)
  rcases on with on|on
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem inner_last {H i c : Nat} (big : 2*(i+1)+3 ≤ H) :
    last H (i+1) c = last (H-2) i c+2 := by
  have e : H-2-2-2*i = H-2-2*(i+1) := by omega
  simp only [last,e]
  omega

/-! ## The outer track and the inner puzzle -/

abbrev rest (p : Nat → Nat) : Nat → Nat := fun i => p (i+1)
abbrev inner (p : Nat → Nat) : Nat → Nat := fun i => p (i+1)-1

/-- Outer place t and inner places q. -/
def join (t : Nat) (q : Nat → Nat) : Nat → Nat
  | 0 => t
  | i+1 => q i+1

theorem inner_join (t : Nat) (q : Nat → Nat) : inner (join t q) = q := by
  funext i
  simp [inner,join]

theorem place_pos {n H : Nat} {c p : Nat → Nat} {y : Nat} (big : 2*n+1 ≤ H) (h : At n H c p y)
    (pos : 1 ≤ y) {i : Nat} (hi : i < n) : 1 ≤ p i := by
  have := (h.2 i hi).2
  false_or_by_contra
  have z : p i = 0 := by omega
  rw [z,height_zero (by omega)] at this
  omega

theorem At.inner {n H : Nat} {c p : Nat → Nat} {y : Nat} (big : 2*(n+1)+1 ≤ H)
    (h : At (n+1) H c p y) (lo : 1 ≤ y) (hi : y+1 ≤ H) : At n (H-2) (rest c) (inner p) (y-1) := by
  refine ⟨by omega,fun i hn => ?_⟩
  have pos := place_pos big h lo (i:=i+1) (by omega)
  have at' := h.2 (i+1) (by omega)
  have len := inner_last (H:=H) (i:=i) (c:=c (i+1)) (by omega)
  have le : p (i+1)-1 ≤ last (H-2) i (c (i+1)) := by
    by_cases e : p (i+1) = last H (i+1) (c (i+1))
    · have := height_last (H:=H) (i:=i+1) (c:=c (i+1)) (by omega)
      rw [← e] at this
      omega
    omega
  refine ⟨le,?_⟩
  have := inner_height (H:=H) (i:=i) (c:=c (i+1)) (by omega) le
  rw [Nat.sub_add_cancel pos] at this
  show height (H-2) i (c (i+1)) (p (i+1)-1) = _
  omega

theorem At.join {n H : Nat} {c q : Nat → Nat} {r t z : Nat} (big : 2*(n+1)+1 ≤ H)
    (h : At n (H-2) (rest c) q z) (hr : r ≤ 2*c 0) (on : On H (H-2) r t (z+1)) :
    At (n+1) H c (join t q) (z+1) := by
  have low := h.1
  refine ⟨by omega,fun i hn => ?_⟩
  cases i with
  | zero =>
    refine ⟨?_,height_of (by omega) hr on (Or.inl (by omega)) (Or.inl (by omega)) (by omega)⟩
    have := Nat.mul_le_mul_right (H-2) hr
    have more : r % 2 = 1 → (r+1)*(H-2) ≤ 2*c 0*(H-2) := fun _ => Nat.mul_le_mul_right _ (by omega)
    have := Nat.succ_mul r (H-2)
    rw [Nat.succ_eq_add_one] at this
    show t ≤ H+2*c 0*(H-2-0)
    rw [Nat.sub_zero]
    rcases on with on|on
    · omega
    · have := more on.1; omega
  | succ i =>
    have at' := h.2 i (by omega)
    have len := inner_last (H:=H) (i:=i) (c:=c (i+1)) (by omega)
    refine ⟨?_,?_⟩
    · have : q i ≤ last (H-2) i (c (i+1)) := at'.1
      show q i+1 ≤ _
      omega
    · show height H (i+1) (c (i+1)) (q i+1) = _
      rw [inner_height (by omega) at'.1,at'.2]

/-! ## Ranks -/

/-- Place p at height y is number x on the way. Inside the outer track an even
run goes through the inner puzzle forwards and an odd run goes backwards. -/
def Rank : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat → Prop
  | 0, _, _, _, y, x => x = y
  | n+1, H, c, p, y, x => y = 0 ∧ x = 0 ∨ y = H ∧ x = length (n+1) H c ∨
      1 ≤ y ∧ y+1 ≤ H ∧ ∃ r s, r ≤ 2*c 0 ∧ On H (H-2) r (p 0) y ∧
        Rank n (H-2) (rest c) (inner p) (y-1) s ∧
        (r % 2 = 0 ∧ x = 1+r*length n (H-2) (rest c)+s ∨
         r % 2 = 1 ∧ x+s = 1+(r+1)*length n (H-2) (rest c))

theorem length_succ (n H : Nat) (c : Nat → Nat) :
    length (n+1) H c = 2+2*c 0*length n (H-2) (rest c)+length n (H-2) (rest c) := by
  have := Nat.succ_mul (2*c 0) (length n (H-2) (rest c))
  rw [Nat.succ_eq_add_one] at this
  show 2+(2*c 0+1)*length n (H-2) (rest c) = _
  omega

theorem length_pos (n H : Nat) (c : Nat → Nat) (h : 2*n+1 ≤ H) : 1 ≤ length n H c := by
  cases n with
  | zero => simp only [length]; omega
  | succ n => simp only [length]; omega

theorem rank_ends (n : Nat) : ∀ {H : Nat} {c p : Nat → Nat} {y x : Nat}, 2*n+1 ≤ H → y ≤ H →
    Rank n H c p y x → x ≤ length n H c ∧ (y = 0 ↔ x = 0) ∧ (y = H ↔ x = length n H c) := by
  induction n with
  | zero =>
    intro H c p y x _ hy h
    simp only [Rank] at h
    simp only [length]
    omega
  | succ n ih =>
    intro H c p y x big _ h
    simp only [length]
    rcases h with h|h|⟨lo,hi,r,s,hr,_,h,hx⟩
    · omega
    · simp only [length] at h
      omega
    have := (ih (by omega) (by omega) h).1
    change x ≤ 2+(2*c 0+1)*length n (H-2) (rest c) ∧ _ ∧ (_ ↔ x = 2+(2*c 0+1)*length n (H-2) (rest c))
    generalize length n (H-2) (rest c) = L at *
    have a := Nat.mul_le_mul_right L hr
    have b := Nat.succ_mul r L
    have d := Nat.succ_mul (2*c 0) L
    have e : r % 2 = 1 → (r+1)*L ≤ 2*c 0*L := fun _ => Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_eq_add_one] at b d
    rcases hx with hx|hx
    · omega
    · have := e hx.1; omega

theorem rank_low (n H : Nat) (c p : Nat → Nat) : Rank n H c p 0 0 := by
  cases n with
  | zero => rfl
  | succ n => exact Or.inl ⟨rfl,rfl⟩

theorem rank_high (n H : Nat) (c p : Nat → Nat) : Rank n H c p H (length n H c) := by
  cases n with
  | zero => rfl
  | succ n => exact Or.inr (Or.inl ⟨rfl,rfl⟩)

/-! ## A beat changes the rank by one -/

/-- A follower that turns on the outer track passes from one run to the next. -/
theorem outer_step {H c r t u y z : Nat} (big : 3 ≤ H) (hr : r ≤ 2*c) (on : On H (H-2) r t y)
    (ly : 1 ≤ y) (hy : y+1 ≤ H) (lz : 1 ≤ z) (hz : z+1 ≤ H) (yz : z = y+1 ∨ y = z+1)
    (tu : u = t+1 ∨ t = u+1) (hu : height H 0 c u = z) :
    ∃ r', r' ≤ 2*c ∧ On H (H-2) r' u z ∧
      (r' = r ∨ r' = r+1 ∧ (r % 2 = 0 ∧ y+1 = H ∨ r % 2 = 1 ∧ y = 1) ∨
        r = r'+1 ∧ (r % 2 = 0 ∧ y = 1 ∨ r % 2 = 1 ∧ y+1 = H)) := by
  have at' : ∀ w, On H (H-2) r u w → (1 ≤ w ∨ r = 0) → (w+1 ≤ H ∨ r = 2*c) → w ≤ H → w = z :=
    fun w on a b top => (height_of (i:=0) (by omega) hr on a b top).symm.trans hu
  by_cases same : On H (H-2) r u z
  · exact ⟨r,hr,same,Or.inl rfl⟩
  have up := Nat.succ_mul r (H-2)
  rw [Nat.succ_eq_add_one] at up
  by_cases fwd : u = t+1
  · rcases on with on|on
    · have z1 : y = z+1 := by
        false_or_by_contra
        exact same (Or.inl (by omega))
      have yH : y+1 = H := by
        false_or_by_contra
        have := at' (y+1) (Or.inl (by omega)) (by omega) (by omega) (by omega)
        omega
      have : r ≠ 2*c := fun e => by
        have := at' (y+1) (Or.inl (by omega)) (by omega) (by omega) (by omega)
        omega
      exact ⟨r+1,by omega,Or.inr (by omega),Or.inr (Or.inl (by omega))⟩
    · have z1 : z = y+1 := by
        false_or_by_contra
        exact same (Or.inr (by omega))
      have y1 : y = 1 := by
        false_or_by_contra
        have := at' (y-1) (Or.inr (by omega)) (by omega) (by omega) (by omega)
        omega
      exact ⟨r+1,by omega,Or.inl (by omega),Or.inr (Or.inl (by omega))⟩
  have r0 : r ≠ 0 := by
    intro e
    subst e
    rcases on with on|on
    · by_cases z1 : y = z+1
      · exact same (Or.inl (by omega))
      have := at' (y-1) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      omega
    · omega
  obtain ⟨q,rfl⟩ : ∃ q, r = q+1 := ⟨r-1,by omega⟩
  have down := Nat.succ_mul q (H-2)
  rw [Nat.succ_eq_add_one] at down
  rcases on with on|on
  · have z1 : z = y+1 := by
      false_or_by_contra
      exact same (Or.inl (by omega))
    have y1 : y = 1 := by
      false_or_by_contra
      have := at' (y-1) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      omega
    exact ⟨q,by omega,Or.inr (by omega),Or.inr (Or.inr (by omega))⟩
  · have z1 : y = z+1 := by
      false_or_by_contra
      exact same (Or.inr (by omega))
    have yH : y+1 = H := by
      false_or_by_contra
      have := at' (y+1) (Or.inr (by omega)) (by omega) (by omega) (by omega)
      omega
    exact ⟨q,by omega,Or.inl (by omega),Or.inr (Or.inr (by omega))⟩

/-- The rank moves by one with the inner rank, also where the run changes. -/
theorem rank_shift {H L r r' s s' x y : Nat} (hs' : s' ≤ L)
    (hx : r % 2 = 0 ∧ x = 1+r*L+s ∨ r % 2 = 1 ∧ x+s = 1+(r+1)*L)
    (near : s' = s+1 ∨ s = s'+1) (y0 : y = 1 → s = 0) (yH : y+1 = H → s = L)
    (move : r' = r ∨ r' = r+1 ∧ (r % 2 = 0 ∧ y+1 = H ∨ r % 2 = 1 ∧ y = 1) ∨
      r = r'+1 ∧ (r % 2 = 0 ∧ y = 1 ∨ r % 2 = 1 ∧ y+1 = H)) :
    ∃ w, (r' % 2 = 0 ∧ w = 1+r'*L+s' ∨ r' % 2 = 1 ∧ w+s' = 1+(r'+1)*L) ∧
      (w = x+1 ∨ x = w+1) := by
  have a := Nat.succ_mul r L
  have b := Nat.succ_mul (r+1) L
  have d := Nat.succ_mul r' L
  rw [Nat.succ_eq_add_one] at a b d
  rcases move with rfl|⟨rfl,⟨e,f⟩|⟨e,f⟩⟩|⟨rfl,⟨e,f⟩|⟨e,f⟩⟩
  · rcases hx with hx|hx
    · exact ⟨_,Or.inl ⟨hx.1,rfl⟩,by omega⟩
    · exact ⟨1+(r'+1)*L-s',Or.inr ⟨hx.1,by omega⟩,by omega⟩
  · have := yH f
    exact ⟨1+(r+1+1)*L-s',Or.inr ⟨by omega,by omega⟩,by omega⟩
  · have := y0 f
    exact ⟨1+(r+1)*L+s',Or.inl ⟨by omega,rfl⟩,by omega⟩
  · have := y0 f
    exact ⟨1+(r'+1)*L-s',Or.inr ⟨by omega,by omega⟩,by omega⟩
  · have := yH f
    exact ⟨1+r'*L+s',Or.inl ⟨by omega,rfl⟩,by omega⟩

/-- The last place of the outer track. -/
theorem outer_last {H c t : Nat} (big : 3 ≤ H) (ht : t ≤ last H 0 c) (h : height H 0 c t = H) :
    t = H+2*c*(H-2) := top (by omega) ht h

theorem first_run {H r t : Nat} (big : 3 ≤ H) (on : On H (H-2) r t 1) (ht : t = 1) : r = 0 := by
  rcases on with on|on
  · have : r*(H-2) = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h|h <;> omega
  · omega

theorem last_run {H c r t : Nat} (big : 3 ≤ H) (hr : r ≤ 2*c) (on : On H (H-2) r t (H-1))
    (ht : t+1 = H+2*c*(H-2)) : r = 2*c := by
  have pos : 0 < H-2 := by omega
  rcases on with on|on
  · exact Nat.eq_of_mul_eq_mul_right pos (by omega)
  · have := Nat.succ_mul (2*c) (H-2)
    rw [Nat.succ_eq_add_one] at this
    have : r = 2*c+1 := Nat.eq_of_mul_eq_mul_right pos (by omega)
    omega

theorem outer_bound {H c t : Nat} (ht : t ≤ last H 0 c) : t ≤ H+2*c*(H-2) := ht

/-- A beat from the bottom. -/
theorem step_low {n H : Nat} {c p q : Nat → Nat} {z : Nat} (big : 2*(n+1)+1 ≤ H)
    (m : Move (n+1) H c p 0 q z) : Rank (n+1) H c q z 1 := by
  have h := m.1.2 0 (by omega)
  have p0 := bottom (by omega) h.1 h.2
  have z1 : z = 1 := by have := m.2.2.1; omega
  have q0 : q 0 = 1 := by have := m.2.2.2 0 (by omega); omega
  subst z1
  exact Or.inr (Or.inr ⟨by omega,by omega,0,0,Nat.zero_le _,Or.inl ⟨rfl,by omega⟩,
    rank_low _ _ _ _,Or.inl ⟨rfl,by omega⟩⟩)

/-- A beat from the top. -/
theorem step_high {n H : Nat} {c p q : Nat → Nat} {z : Nat} (big : 2*(n+1)+1 ≤ H)
    (m : Move (n+1) H c p H q z) : ∃ w, Rank (n+1) H c q z w ∧ length (n+1) H c = w+1 := by
  have h := m.1.2 0 (by omega)
  have e := outer_last (by omega) h.1 h.2
  have l0 := outer_bound (m.2.1.2 0 (by omega)).1
  have z1 : z = H-1 := by have := m.2.2.1; have := m.2.1.1; omega
  have q0 : q 0+1 = H+2*c 0*(H-2) := by have := m.2.2.2 0 (by omega); omega
  subst z1
  refine ⟨1+2*c 0*length n (H-2) (rest c)+length n (H-2) (rest c),Or.inr (Or.inr ⟨by omega,
    by omega,2*c 0,length n (H-2) (rest c),Nat.le_refl _,Or.inl ⟨by omega,by omega⟩,?_,
    Or.inl ⟨by omega,rfl⟩⟩),?_⟩
  · have e : H-1-1 = H-2 := by omega
    rw [e]
    exact rank_high _ _ _ _
  · rw [length_succ]
    omega

/-- Two places away from both ends leave a beat of the inner puzzle. -/
theorem Move.inner {n H : Nat} {c p q : Nat → Nat} {y z : Nat} (big : 2*(n+1)+1 ≤ H)
    (m : Move (n+1) H c p y q z) (ly : 1 ≤ y) (hy : y+1 ≤ H) (lz : 1 ≤ z) (hz : z+1 ≤ H) :
    Move n (H-2) (rest c) (inner p) (y-1) (inner q) (z-1) := by
  refine ⟨m.1.inner big ly hy,m.2.1.inner big lz hz,by have := m.2.2.1; omega,fun i hn => ?_⟩
  have a := place_pos big m.1 ly (i:=i+1) (by omega)
  have b := place_pos big m.2.1 lz (i:=i+1) (by omega)
  have := m.2.2.2 (i+1) (by omega)
  show q (i+1)-1 = p (i+1)-1+1 ∨ p (i+1)-1 = q (i+1)-1+1
  omega

/-- A beat to the bottom. -/
theorem step_to_low {n H : Nat} {c p q : Nat → Nat} {y r s x : Nat} (big : 2*(n+1)+1 ≤ H)
    (m : Move (n+1) H c p y q 0) (on : On H (H-2) r (p 0) y) (s0 : y = 1 → s = 0)
    (hx : r % 2 = 0 ∧ x = 1+r*length n (H-2) (rest c)+s ∨
      r % 2 = 1 ∧ x+s = 1+(r+1)*length n (H-2) (rest c)) : x = 0+1 := by
  have h := m.2.1.2 0 (by omega)
  have q0 := bottom (by omega) h.1 h.2
  have y1 : y = 1 := by have := m.2.2.1; omega
  have p0 : p 0 = 1 := by have := m.2.2.2 0 (by omega); omega
  subst y1
  have r0 := first_run (by omega) on p0
  subst r0
  have := s0 rfl
  omega

/-- A beat to the top. -/
theorem step_to_high {n H : Nat} {c p q : Nat → Nat} {y r s x : Nat} (big : 2*(n+1)+1 ≤ H)
    (m : Move (n+1) H c p y q H) (hr : r ≤ 2*c 0) (on : On H (H-2) r (p 0) y)
    (s1 : y+1 = H → s = length n (H-2) (rest c))
    (hx : r % 2 = 0 ∧ x = 1+r*length n (H-2) (rest c)+s ∨
      r % 2 = 1 ∧ x+s = 1+(r+1)*length n (H-2) (rest c)) : length (n+1) H c = x+1 := by
  have h := m.2.1.2 0 (by omega)
  have q0 := outer_last (by omega) h.1 h.2
  have y1 : y = H-1 := by have := m.2.2.1; have := m.1.1; omega
  have p1 := outer_bound (m.1.2 0 (by omega)).1
  have p0 : p 0+1 = H+2*c 0*(H-2) := by have := m.2.2.2 0 (by omega); omega
  subst y1
  have r1 := last_run (by omega) hr on p0
  subst r1
  have := s1 (by omega)
  rw [length_succ]
  omega

theorem step (n : Nat) : ∀ {H : Nat} {c p q : Nat → Nat} {y z x : Nat}, 2*n+1 ≤ H →
    Move n H c p y q z → Rank n H c p y x → ∃ w, Rank n H c q z w ∧ (w = x+1 ∨ x = w+1) := by
  induction n with
  | zero =>
    intro H c p q y z x _ m h
    exact ⟨z,rfl,by have := m.2.2.1; simp only [Rank] at h; omega⟩
  | succ n ih =>
    intro H c p q y z x big m h
    rcases h with h|h|⟨lo,hi,r,s,hr,on,h,hx⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨1,step_low big m,Or.inl rfl⟩
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨w,a,b⟩ := step_high big m
      exact ⟨w,a,Or.inr b⟩
    have ends := rank_ends n (by omega) (by omega) h
    have y0 : y = 1 → s = 0 := fun e => ends.2.1.mp (by omega)
    have yH : y+1 = H → s = length n (H-2) (rest c) := fun e => ends.2.2.mp (by omega)
    by_cases z0 : z = 0
    · subst z0
      exact ⟨0,rank_low _ _ _ _,Or.inr (step_to_low big m on y0 hx)⟩
    by_cases zH : z = H
    · subst zH
      exact ⟨_,rank_high _ _ _ _,Or.inl (step_to_high big m hr on yH hx)⟩
    have zb := m.2.1.1
    have lz : 1 ≤ z := by omega
    have hz : z+1 ≤ H := by omega
    obtain ⟨r',hr',on',move⟩ := outer_step (by omega) hr on lo hi lz hz m.2.2.1
      (m.2.2.2 0 (by omega)) (m.2.1.2 0 (by omega)).2
    obtain ⟨s',hs,near'⟩ := ih (by omega) (m.inner big lo hi lz hz) h
    obtain ⟨w,a,b⟩ := rank_shift (H:=H) (y:=y) (rank_ends n (by omega) (by omega) hs).1 hx near'
      y0 yH move
    exact ⟨w,Or.inr (Or.inr ⟨lz,hz,r',s',hr',on',hs,a⟩),b⟩

/-! ## Some beat always raises the rank -/

/-- A beat of the inner puzzle together with the outer follower on run r. -/
theorem carry {n H : Nat} {c p q : Nat → Nat} {r y z : Nat} (big : 2*(n+1)+1 ≤ H)
    (hp : At (n+1) H c p y) (lo : 1 ≤ y) (hr : r ≤ 2*c 0) (on : On H (H-2) r (p 0) y)
    (m : Move n (H-2) (rest c) (inner p) (y-1) q z) :
    ∃ t, On H (H-2) r t (z+1) ∧ Move (n+1) H c p y (join t q) (z+1) := by
  obtain ⟨_,hq,yz,near⟩ := m
  have top := hq.1
  obtain ⟨t,on',near0⟩ : ∃ t, On H (H-2) r t (z+1) ∧ (t = p 0+1 ∨ p 0 = t+1) := by
    clear near hp hq hr
    rcases on with on|on
    · exact ⟨z+1+r*(H-2),Or.inl ⟨on.1,rfl⟩,by omega⟩
    · exact ⟨H+r*(H-2)-(z+1),Or.inr ⟨on.1,by omega⟩,by omega⟩
  refine ⟨t,on',hp,hq.join big hr on',by omega,fun i hn => ?_⟩
  cases i with
  | zero => exact near0
  | succ i =>
    have a := near i (by omega)
    have b := place_pos big hp lo (i:=i+1) (by omega)
    show q i+1 = p (i+1)+1 ∨ p (i+1) = q i+1+1
    change q i = p (i+1)-1+1 ∨ p (i+1)-1 = q i+1 at a
    omega

theorem all_first {n H : Nat} {c : Nat → Nat} (big : 2*n+1 ≤ H) : At n H c (fun _ => 1) 1 :=
  ⟨by omega,fun _ _ => ⟨by simp only [last]; omega,height_first (by omega)⟩⟩

theorem all_zero {n H : Nat} {c : Nat → Nat} (big : 2*n+1 ≤ H) : At n H c (fun _ => 0) 0 :=
  ⟨by omega,fun _ _ => ⟨Nat.zero_le _,height_zero (by omega)⟩⟩

theorem all_last {n H : Nat} {c : Nat → Nat} (big : 2*n+1 ≤ H) :
    At n H c (fun i => last H i (c i)) H :=
  ⟨Nat.le_refl _,fun _ _ => ⟨Nat.le_refl _,height_last (by omega)⟩⟩

theorem all_before {n H : Nat} {c : Nat → Nat} (big : 2*n+1 ≤ H) :
    At n H c (fun i => last H i (c i)-1) (H-1) :=
  ⟨by omega,fun _ _ => ⟨Nat.sub_le _ _,height_before (by omega)⟩⟩

/-- At a turn the run can be chosen so that the rank can rise, unless the inner
puzzle is done on the last run. -/
theorem runs_up {H L c r s t y x : Nat} (big : 3 ≤ H) (hr : r ≤ 2*c)
    (on : On H (H-2) r t y) (hx : r % 2 = 0 ∧ x = 1+r*L+s ∨ r % 2 = 1 ∧ x+s = 1+(r+1)*L)
    (sz : s ≤ L) (pos : 1 ≤ L) (y0 : s = 0 → y = 1) (yH : s = L → y+1 = H) :
    (∃ r, r ≤ 2*c ∧ On H (H-2) r t y ∧ (r % 2 = 0 ∧ x = 1+r*L+s ∧ s < L ∨
      r % 2 = 1 ∧ x+s = 1+(r+1)*L ∧ 0 < s)) ∨
    s = L ∧ t+1 = H+2*c*(H-2) ∧ x+1 = 2+2*c*L+L := by
  have up1 := Nat.succ_mul r (H-2)
  have up2 := Nat.succ_mul r L
  have up3 := Nat.succ_mul (r+1) L
  rw [Nat.succ_eq_add_one] at up1 up2 up3
  rcases hx with ⟨e,a⟩|⟨e,a⟩
  · have on : t = y+r*(H-2) := by rcases on with on|on <;> omega
    by_cases good : s < L
    · exact Or.inl ⟨r,hr,Or.inl ⟨e,on⟩,Or.inl ⟨e,a,good⟩⟩
    have s1 : s = L := by omega
    have := yH s1
    by_cases turn : r = 2*c
    · subst turn
      exact Or.inr ⟨s1,by omega,by omega⟩
    · exact Or.inl ⟨r+1,by omega,Or.inr ⟨by omega,by omega⟩,Or.inr ⟨by omega,by omega,by omega⟩⟩
  · have on : t+y = H+r*(H-2) := by rcases on with on|on <;> omega
    by_cases good : 0 < s
    · exact Or.inl ⟨r,hr,Or.inr ⟨e,on⟩,Or.inr ⟨e,a,good⟩⟩
    have s0 : s = 0 := by omega
    have := y0 s0
    exact Or.inl ⟨r+1,by omega,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨by omega,by omega,by omega⟩⟩

theorem runs_down {H L c r s t y x : Nat} (big : 3 ≤ H) (hr : r ≤ 2*c)
    (on : On H (H-2) r t y) (hx : r % 2 = 0 ∧ x = 1+r*L+s ∨ r % 2 = 1 ∧ x+s = 1+(r+1)*L)
    (sz : s ≤ L) (pos : 1 ≤ L) (y0 : s = 0 → y = 1) (yH : s = L → y+1 = H) :
    (∃ r, r ≤ 2*c ∧ On H (H-2) r t y ∧ (r % 2 = 0 ∧ x = 1+r*L+s ∧ 0 < s ∨
      r % 2 = 1 ∧ x+s = 1+(r+1)*L ∧ s < L)) ∨ y = 1 ∧ t = 1 ∧ x = 1 := by
  rcases hx with ⟨e,a⟩|⟨e,a⟩
  · have on : t = y+r*(H-2) := by rcases on with on|on <;> omega
    by_cases good : 0 < s
    · exact Or.inl ⟨r,hr,Or.inl ⟨e,on⟩,Or.inl ⟨e,a,good⟩⟩
    have s0 : s = 0 := by omega
    have := y0 s0
    by_cases turn : r = 0
    · subst turn
      exact Or.inr ⟨by omega,by omega,by omega⟩
    obtain ⟨q,rfl⟩ : ∃ q, r = q+1 := ⟨r-1,by omega⟩
    have up1 := Nat.succ_mul q (H-2)
    rw [Nat.succ_eq_add_one] at up1
    exact Or.inl ⟨q,by omega,Or.inr ⟨by omega,by omega⟩,Or.inr ⟨by omega,by omega,by omega⟩⟩
  · have on : t+y = H+r*(H-2) := by rcases on with on|on <;> omega
    by_cases good : s < L
    · exact Or.inl ⟨r,hr,Or.inr ⟨e,on⟩,Or.inr ⟨e,a,good⟩⟩
    have s1 : s = L := by omega
    have := yH s1
    obtain ⟨q,rfl⟩ : ∃ q, r = q+1 := ⟨r-1,by omega⟩
    have up1 := Nat.succ_mul q (H-2)
    have up2 := Nat.succ_mul q L
    have up3 := Nat.succ_mul (q+1) L
    rw [Nat.succ_eq_add_one] at up1 up2 up3
    exact Or.inl ⟨q,by omega,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨by omega,by omega,by omega⟩⟩

/-- Below the top some beat raises the rank by one and above the bottom some
beat lowers it by one. -/
theorem progress (n : Nat) : ∀ {H : Nat} {c p : Nat → Nat} {y x : Nat}, 2*n+1 ≤ H →
    At n H c p y → Rank n H c p y x →
    (x < length n H c → ∃ q z, Move n H c p y q z ∧ Rank n H c q z (x+1)) ∧
    (0 < x → ∃ q z w, Move n H c p y q z ∧ Rank n H c q z w ∧ w+1 = x) := by
  induction n with
  | zero =>
    intro H c p y x _ hp h
    have e : x = y := h
    subst e
    have none : ∀ {z}, z ≤ H → At 0 H c p z := fun hz => ⟨hz,fun i hi => absurd hi (by omega)⟩
    refine ⟨fun hx => ⟨p,x+1,⟨hp,none hx,Or.inl rfl,fun i hi => absurd hi (by omega)⟩,rfl⟩,
      fun hx => ⟨p,x-1,x-1,⟨hp,none (by have := hp.1; omega),Or.inr (by omega),
        fun i hi => absurd hi (by omega)⟩,rfl,by omega⟩⟩
  | succ n ih =>
    intro H c p y x big hp h
    have len := length_succ n H c
    have L1 := length_pos n (H-2) (rest c) (by omega)
    rcases h with h|h|⟨lo,hi,r,s,hr,on,h,hx⟩
    · obtain ⟨rfl,rfl⟩ := h
      have m : Move (n+1) H c p 0 (fun _ => 1) 1 := ⟨hp,all_first big,Or.inl rfl,fun i hn =>
        Or.inl (by rw [bottom (by omega) (hp.2 i hn).1 (hp.2 i hn).2])⟩
      exact ⟨fun _ => ⟨_,1,m,step_low big m⟩,fun a => absurd a (Nat.lt_irrefl 0)⟩
    · obtain ⟨rfl,rfl⟩ := h
      have m : Move (n+1) y c p y (fun i => last y i (c i)-1) (y-1) := by
        refine ⟨hp,all_before big,Or.inr (by omega),fun i hn => Or.inr ?_⟩
        have := top (by omega) (hp.2 i hn).1 (hp.2 i hn).2
        have pos : 1 ≤ last y i (c i) := by simp only [last]; omega
        show p i = last y i (c i)-1+1
        omega
      obtain ⟨w,a,b⟩ := step_high big m
      exact ⟨fun a => absurd a (Nat.lt_irrefl _),fun _ => ⟨_,_,w,m,a,b.symm⟩⟩
    have hin := hp.inner big lo hi
    have ends := rank_ends n (by omega) (by omega) h
    have next := ih (by omega) hin h
    -- On an even run the rank follows the inner rank, on an odd run it runs against it.
    have up : ∀ r, r ≤ 2*c 0 → On H (H-2) r (p 0) y →
        (r % 2 = 0 ∧ x = 1+r*length n (H-2) (rest c)+s ∧ s < length n (H-2) (rest c) ∨
          r % 2 = 1 ∧ x+s = 1+(r+1)*length n (H-2) (rest c) ∧ 0 < s) →
        ∃ q z, Move (n+1) H c p y q z ∧ Rank (n+1) H c q z (x+1) := by
      intro r hr on way
      have go : ∀ q z w, Move n (H-2) (rest c) (inner p) (y-1) q z → Rank n (H-2) (rest c) q z w →
          (r % 2 = 0 ∧ x+1 = 1+r*length n (H-2) (rest c)+w ∨
            r % 2 = 1 ∧ x+1+w = 1+(r+1)*length n (H-2) (rest c)) →
          ∃ q z, Move (n+1) H c p y q z ∧ Rank (n+1) H c q z (x+1) := by
        intro q z w m k e
        obtain ⟨t,on',m'⟩ := carry big hp lo hr on m
        have := m.2.1.1
        refine ⟨_,_,m',Or.inr (Or.inr ⟨by omega,by omega,r,w,hr,on',?_,e⟩)⟩
        rw [inner_join]
        exact k
      rcases way with ⟨e,a,b⟩|⟨e,a,b⟩
      · obtain ⟨q,z,m,k⟩ := next.1 b
        exact go q z _ m k (Or.inl ⟨e,by omega⟩)
      · obtain ⟨q,z,w,m,k,d⟩ := next.2 b
        exact go q z w m k (Or.inr ⟨e,by omega⟩)
    have down : ∀ r, r ≤ 2*c 0 → On H (H-2) r (p 0) y →
        (r % 2 = 0 ∧ x = 1+r*length n (H-2) (rest c)+s ∧ 0 < s ∨
          r % 2 = 1 ∧ x+s = 1+(r+1)*length n (H-2) (rest c) ∧ s < length n (H-2) (rest c)) →
        ∃ q z w, Move (n+1) H c p y q z ∧ Rank (n+1) H c q z w ∧ w+1 = x := by
      intro r hr on way
      have go : ∀ q z w v, Move n (H-2) (rest c) (inner p) (y-1) q z →
          Rank n (H-2) (rest c) q z w → v+1 = x →
          (r % 2 = 0 ∧ v = 1+r*length n (H-2) (rest c)+w ∨
            r % 2 = 1 ∧ v+w = 1+(r+1)*length n (H-2) (rest c)) →
          ∃ q z w, Move (n+1) H c p y q z ∧ Rank (n+1) H c q z w ∧ w+1 = x := by
        intro q z w v m k d e
        obtain ⟨t,on',m'⟩ := carry big hp lo hr on m
        have := m.2.1.1
        refine ⟨_,_,v,m',Or.inr (Or.inr ⟨by omega,by omega,r,w,hr,on',?_,e⟩),d⟩
        rw [inner_join]
        exact k
      have grow := Nat.succ_mul r (length n (H-2) (rest c))
      rw [Nat.succ_eq_add_one] at grow
      rcases way with ⟨e,a,b⟩|⟨e,a,b⟩
      · obtain ⟨q,z,w,m,k,d⟩ := next.2 b
        exact go q z w (x-1) m k (by omega) (Or.inl ⟨e,by omega⟩)
      · obtain ⟨q,z,m,k⟩ := next.1 b
        exact go q z _ (x-1) m k (by omega) (Or.inr ⟨e,by omega⟩)
    have y0 : s = 0 → y = 1 := fun e => by have := ends.2.1.mpr e; omega
    have yH : s = length n (H-2) (rest c) → y+1 = H := fun e => by
      have := ends.2.2.mpr e; omega
    have sz := ends.1
    have p1 := hp.2 0 (by omega)
    clear ih next
    constructor
    · intro _
      rcases runs_up (by omega) hr on hx sz L1 y0 yH with ⟨r,hr,on,way⟩|⟨s1,p3,full⟩
      · exact up r hr on way
      -- The inner puzzle is done and the outer follower climbs to the top.
      clear up down
      have y1 : y = H-1 := by have := yH s1; omega
      subst y1
      have in1 : At n (H-2) (rest c) (inner p) (H-2) := by
        have e : H-1-1 = H-2 := by omega
        rwa [e] at hin
      have full : x+1 = length (n+1) H c := by rw [len]; exact full
      refine ⟨fun i => last H i (c i),H,⟨hp,all_last big,by omega,fun i hn => Or.inl ?_⟩,?_⟩
      · cases i with
        | zero => exact p3.symm
        | succ i =>
          have b := place_pos big hp lo (i:=i+1) (by omega)
          have e := top (by omega) (in1.2 i (by omega)).1 (in1.2 i (by omega)).2
          have l := inner_last (H:=H) (i:=i) (c:=c (i+1)) (by omega)
          change p (i+1)-1 = last (H-2) i (c (i+1)) at e
          show last H (i+1) (c (i+1)) = p (i+1)+1
          omega
      · rw [full]
        exact rank_high _ _ _ _
    · intro _
      rcases runs_down (by omega) hr on hx sz L1 y0 yH with ⟨r,hr,on,way⟩|⟨y1,p3,x1⟩
      · exact down r hr on way
      -- Everyone is one step above the start.
      clear up down
      subst y1
      refine ⟨fun _ => 0,0,0,⟨hp,all_zero big,Or.inr rfl,fun i hn => Or.inr ?_⟩,
        rank_low _ _ _ _,x1.symm⟩
      cases i with
      | zero => exact p3
      | succ i =>
        have b := place_pos big hp lo (i:=i+1) (by omega)
        have e := bottom (by omega) (hin.2 i (by omega)).1 (hin.2 i (by omega)).2
        change p (i+1)-1 = 0 at e
        show p (i+1) = 0+1
        omega

/-! ## The shortest escape -/

/-- No route is shorter than the difference of the ranks. -/
theorem route_rank {n H : Nat} {c : Nat → Nat} (pos : 0 < n) (big : 2*n+1 ≤ H) (k : Nat) :
    ∀ {p q : Nat → Nat} {y x : Nat}, At n H c p y → Rank n H c p y x → Route n H c k p q →
      (∀ i, i < n → q i = last H i (c i)) → length n H c ≤ x+k := by
  induction k with
  | zero =>
    intro p q y x hp h e done
    have yH : y = H := by
      rw [← (hp.2 0 pos).2,e 0 pos,done 0 pos,height_last (by omega)]
    have := (rank_ends n big hp.1 h).2.2.mp yH
    omega
  | succ k ih =>
    intro p q y x hp h r done
    obtain ⟨m,y',z,mv,r⟩ := r
    have yy : y = y' := by rw [← (hp.2 0 pos).2,(mv.1.2 0 pos).2]
    subst yy
    obtain ⟨w,a,b⟩ := step n big mv h
    have := ih mv.2.1 a r done
    omega

/-- From rank x the top can be reached in the missing number of beats. -/
theorem climb {n H : Nat} {c : Nat → Nat} (big : 2*n+1 ≤ H) (k : Nat) :
    ∀ {p : Nat → Nat} {y x : Nat}, At n H c p y → Rank n H c p y x → x+k = length n H c →
      Route n H c k p (fun i => last H i (c i)) := by
  induction k with
  | zero =>
    intro p y x hp h e i hi
    have yH : y = H := (rank_ends n big hp.1 h).2.2.mpr (by omega)
    exact top (by omega) (hp.2 i hi).1 ((hp.2 i hi).2.trans yH)
  | succ k ih =>
    intro p y x hp h e
    obtain ⟨q,z,mv,r⟩ := (progress n big hp h).1 (by omega)
    exact ⟨q,y,z,mv,ih mv.2.1 r (by omega)⟩

/-- **Exact length.** For every number n of nested tracks, every list of turn
counts and every height from 2n+1 on, `length n H c` beats bring all followers
from the bottom to the top and no fewer do. -/
theorem shortest {n H : Nat} (c : Nat → Nat) (pos : 0 < n) (big : 2*n+1 ≤ H) :
    Route n H c (length n H c) (fun _ => 0) (fun i => last H i (c i)) ∧
    ∀ k, Route n H c k (fun _ => 0) (fun i => last H i (c i)) → length n H c ≤ k := by
  refine ⟨climb big _ (all_zero big) (rank_low _ _ _ _) (by omega),fun k r => ?_⟩
  have := route_rank pos big k (all_zero big) (rank_low _ _ _ _) r fun _ _ => rfl
  omega

/-- The product of the run counts of the first j tracks. -/
def runs (c : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => runs c j*(2*c j+1)

/-- P_0 + ... + P_(n-1). -/
def total (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total c j+runs c j

theorem runs_rest (c : Nat → Nat) (j : Nat) :
    runs c (j+1) = (2*c 0+1)*runs (rest c) j := by
  induction j with
  | zero => simp [runs]
  | succ j ih =>
    show runs c (j+1)*(2*c (j+1)+1) = (2*c 0+1)*(runs (rest c) j*(2*c (j+1)+1))
    rw [ih,Nat.mul_assoc]

theorem total_rest (c : Nat → Nat) (j : Nat) :
    total c (j+1) = 1+(2*c 0+1)*total (rest c) j := by
  induction j with
  | zero => simp [runs,total]
  | succ j ih =>
    show total c (j+1)+runs c (j+1) = 1+(2*c 0+1)*(total (rest c) j+runs (rest c) j)
    rw [ih,runs_rest,Nat.mul_add,Nat.add_assoc]

/-- The closed form of the note. -/
theorem length_eq (n : Nat) : ∀ {H : Nat} (c : Nat → Nat), 2*n ≤ H →
    length n H c = 2*total c n+(H-2*n)*runs c n := by
  induction n with
  | zero => intro H _ _; simp [length,total,runs]
  | succ n ih =>
    intro H c h
    show 2+(2*c 0+1)*length n (H-2) (rest c) = _
    have e : H-2-2*n = H-2*(n+1) := by omega
    rw [ih (rest c) (by omega),total_rest,runs_rest,e,Nat.mul_add (2*c 0+1),
      Nat.mul_left_comm _ 2,Nat.mul_left_comm _ (H-2*(n+1))]
    omega

theorem three_total (n : Nat) : 2*total (fun _ => 1) n+1 = 3^n ∧ runs (fun _ => 1) n = 3^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have r : runs (fun _ => 1) (n+1) = runs (fun _ => 1) n*3 := rfl
    have t : total (fun _ => 1) (n+1) = total (fun _ => 1) n+runs (fun _ => 1) n := rfl
    rw [r,t,Nat.pow_succ]
    omega

/-- **Three runs on each track.** With heights 0 to 2n+1 the shortest escape of
n nested tracks with two turns each takes exactly 2*3^n-1 beats. -/
theorem three_runs {n : Nat} (pos : 0 < n) :
    Route n (2*n+1) (fun _ => 1) (2*3^n-1) (fun _ => 0) (fun i => last (2*n+1) i 1) ∧
    ∀ k, Route n (2*n+1) (fun _ => 1) k (fun _ => 0) (fun i => last (2*n+1) i 1) →
      2*3^n-1 ≤ k := by
  have e : length n (2*n+1) (fun _ => 1) = 2*3^n-1 := by
    have t := three_total n
    have one : 2*n+1-2*n = 1 := by omega
    rw [length_eq n (fun _ => 1) (by omega),one,t.2]
    omega
  have := shortest (fun _ => 1) pos (Nat.le_refl (2*n+1))
  rwa [e] at this

/-- The numbers of the note: 5, 17 and 53 beats for one, two and three tracks. -/
example : length 1 3 (fun _ => 1) = 5 ∧ length 2 5 (fun _ => 1) = 17 ∧
    length 3 7 (fun _ => 1) = 53 := by decide

end NestedTracks
