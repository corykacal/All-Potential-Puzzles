/-!
The boards of research/tilt/tilt_corner.md on which the best plan changes after
any chosen number of losses. Append to CornerSlope.lean, CornerBlock.lean,
LatticeBoard.lean and PlanarBoard.lean, in this order, and check with Lean
4.12 and --stdin.

Row y of the board holds the even columns below 2y and the four cells from
2y to 2y+3. The last row is a corridor to the goal. If H is even, two more
cells above the first row make the forward solution one call longer.
-/
namespace BypassBoard
open LatticeBoard PlanarBoard

def pt (x y : Int) : Point 2 := fun i => if i = 0 then x else y

theorem pt_eta (p : Point 2) : pt (p 0) (p 1) = p := by
  have all : ∀ i : Fin 2, (if i = 0 then p 0 else p 1) = p i := by
    intro i
    by_cases h : i = 0
    · rw [if_pos h,h]
    have : i = 1 := by
      revert h i
      decide
    rw [if_neg h,this]
  exact funext all

/-- Right, down the page, and left. -/
def X : Call 2 := (0,true)
def Y : Call 2 := (1,true)
def W : Call 2 := (0,false)

theorem next_X (x y : Int) : next X (pt x y) = pt (x+1) y := by
  funext i
  by_cases h : i = 0 <;> simp [next,X,pt,unit,h]

theorem next_Y (x y : Int) : next Y (pt x y) = pt x (y+1) := by
  funext i
  by_cases h : i = 1
  · subst h; rfl
  have : i = 0 := by
    revert h i
    decide
  subst this
  rfl

theorem next_W (x y : Int) : next W (pt x y) = pt (x-1) y := by
  funext i
  by_cases h : i = 0 <;> simp [next,W,pt,unit,h]
  rfl

/-! ## The board -/

def rows (H : Nat) : Nat := (H+1)/2

/-- The open cells of the board with forward price H. -/
def Free (H : Nat) (x y : Int) : Prop :=
  0 ≤ x ∧ (0 ≤ y ∧ y < rows H ∧ (x < 2*y ∧ x % 2 = 0 ∨ 2*y ≤ x ∧ x ≤ 2*y+3) ∨
    y = rows H ∧ x ≤ 2*rows H+2 ∨ H % 2 = 0 ∧ y = -1 ∧ x ≤ 1)

instance (H : Nat) (x y : Int) : Decidable (Free H x y) := by
  unfold Free; exact inferInstance

def box (H : Nat) : List (Point 2) :=
  (List.range (rows H+2)).bind fun j => (List.range (2*rows H+3)).map fun (i : Nat) => pt i ((j:Int)-1)

variable {H : Nat} {x y : Int} {p : Point 2}

theorem mem_box (h : Free H x y) : pt x y ∈ box H := by
  unfold Free at h
  obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y+1 by omega)
  refine List.mem_bind.mpr ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨i,List.mem_range.mpr (by omega),?_⟩⟩
  rw [← hj,← hi,show y+1-1 = y by omega]

theorem free_row (lo : 0 ≤ y) (hi : y < rows H) :
    Free H x y ↔ 0 ≤ x ∧ (x < 2*y ∧ x % 2 = 0 ∨ 2*y ≤ x ∧ x ≤ 2*y+3) := by
  unfold Free
  omega

theorem free_last : Free H x (rows H) ↔ 0 ≤ x ∧ x ≤ 2*rows H+2 := by
  unfold Free
  omega

theorem free_top : Free H x (-1) ↔ H % 2 = 0 ∧ 0 ≤ x ∧ x ≤ 1 := by
  unfold Free
  omega

theorem free_range (f : Free H x y) : 0 ≤ x ∧ x ≤ 2*rows H+2 ∧ (y = -1 ∧ H % 2 = 0 ∨
    0 ≤ y ∧ y < rows H ∨ y = rows H) := by
  unfold Free at f
  omega

def bypass (H : Nat) : Board 2 where
  cells := (box H).filter fun p => decide (Free H (p 0) (p 1))
  goal := pt (2*rows H+2) (rows H)
  inside := by
    have h : Free H (2*rows H+2) (rows H) := by unfold Free; omega
    exact List.mem_filter.mpr ⟨mem_box h,decide_eq_true h⟩

theorem mem_pt : pt x y ∈ (bypass H).cells ↔ Free H x y :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨mem_box h,decide_eq_true h⟩⟩

theorem mem_cells : p ∈ (bypass H).cells ↔ Free H (p 0) (p 1) := by
  rw [← mem_pt,pt_eta]

set_option maxRecDepth 10000 in
/-- For H = 5 these are the 24 chambers printed in the note. -/
theorem printed : (bypass 5).cells = [
    pt 0 0,pt 1 0,pt 2 0,pt 3 0,
    pt 0 1,pt 2 1,pt 3 1,pt 4 1,pt 5 1,
    pt 0 2,pt 2 2,pt 4 2,pt 5 2,pt 6 2,pt 7 2,
    pt 0 3,pt 1 3,pt 2 3,pt 3 3,pt 4 3,pt 5 3,pt 6 3,pt 7 3,pt 8 3] := by
  decide

/-! ## Slides -/

theorem slide_X (h : Free H x y) : ∃ u, slide (bypass H) X (pt x y) = pt u y ∧ x ≤ u ∧
    Free H u y ∧ ¬ Free H (u+1) y := by
  have spec := slide_spec (bypass H) X (pt x y)
  generalize slide (bypass H) X (pt x y) = q at spec
  have row : q 1 = y := spec.other (i:=1) (by decide)
  have eq : q = pt (q 0) y := by rw [← row,pt_eta]
  have inn := mem_cells.mp (spec.inside (mem_pt.mpr h))
  have out := spec.blocked
  rw [eq,next_X,mem_pt] at out
  rw [row] at inn
  refine ⟨q 0,eq,?_,inn,out⟩
  rcases spec.along with e|e
  · rw [e]; exact Int.le_refl _
  exact Int.le_of_lt e

theorem slide_W (h : Free H x y) : ∃ u, slide (bypass H) W (pt x y) = pt u y ∧ u ≤ x ∧
    Free H u y ∧ ¬ Free H (u-1) y := by
  have spec := slide_spec (bypass H) W (pt x y)
  generalize slide (bypass H) W (pt x y) = q at spec
  have row : q 1 = y := spec.other (i:=1) (by decide)
  have eq : q = pt (q 0) y := by rw [← row,pt_eta]
  have inn := mem_cells.mp (spec.inside (mem_pt.mpr h))
  have out := spec.blocked
  rw [eq,next_W,mem_pt] at out
  rw [row] at inn
  refine ⟨q 0,eq,?_,inn,out⟩
  rcases spec.along with e|e
  · rw [e]; exact Int.le_refl _
  exact Int.le_of_lt e

theorem slide_Y (h : Free H x y) : ∃ v, slide (bypass H) Y (pt x y) = pt x v ∧ y ≤ v ∧
    Free H x v ∧ ¬ Free H x (v+1) := by
  have spec := slide_spec (bypass H) Y (pt x y)
  generalize slide (bypass H) Y (pt x y) = q at spec
  have col : q 0 = x := spec.other (i:=0) (by decide)
  have eq : q = pt x (q 1) := by rw [← col,pt_eta]
  have inn := mem_cells.mp (spec.inside (mem_pt.mpr h))
  have out := spec.blocked
  rw [eq,next_Y,mem_pt] at out
  rw [col] at inn
  refine ⟨q 1,eq,?_,inn,out⟩
  rcases spec.along with e|e
  · rw [e]; exact Int.le_refl _
  exact Int.le_of_lt e

/-- The cell below is open and the next one is not. -/
theorem drop_one (a : Free H x (y+1)) (b : ¬ Free H x (y+2)) :
    slide (bypass H) Y (pt x y) = pt x (y+1) := by
  refine (slide_spec _ _ _).unique (.move ?_ ?_)
  · rw [next_Y]; exact mem_pt.mpr a
  rw [next_Y]
  refine .stop ?_
  rw [next_Y,mem_pt,show y+1+1 = y+2 by omega]
  exact b

theorem drop_two (a : Free H x (y+1)) (b : Free H x (y+2)) (c : ¬ Free H x (y+3)) :
    slide (bypass H) Y (pt x y) = pt x (y+2) := by
  refine (slide_spec _ _ _).unique (.move ?_ ?_)
  · rw [next_Y]; exact mem_pt.mpr a
  rw [next_Y]
  refine .move ?_ ?_
  · rw [next_Y,mem_pt,show y+1+1 = y+2 by omega]; exact b
  rw [next_Y,show y+1+1 = y+2 by omega]
  refine .stop ?_
  rw [next_Y,mem_pt,show y+2+1 = y+3 by omega]
  exact c

theorem rest (b : ¬ Free H x (y+1)) : slide (bypass H) Y (pt x y) = pt x y := by
  refine (slide_spec _ _ _).unique (.stop ?_)
  rw [next_Y,mem_pt]
  exact b

/-! ## Scripts -/

def track (B : Board 2) (p : Point 2) : List (Call 2) → Point 2
  | [] => p
  | c::w => track B (slide B c p) w

theorem run_track (B : Board 2) (z : B.Cell) (w : List (Call 2)) :
    (CornerSlope.run B.step z w).val = track B z.val w := by
  induction w generalizing z with
  | nil => rfl
  | cons c _ ih => exact ih _

theorem solves_track {B : Board 2} {w : List (Call 2)} :
    CornerSlope.Robust B.step B.home 0 w ↔ ∀ p ∈ B.cells, track B p w = B.goal := by
  rw [solves_iff]
  constructor
  · intro h p hp
    have := congrArg Subtype.val (h ⟨p,hp⟩)
    rwa [run_track] at this
  exact fun h z => Subtype.ext ((run_track B z w).trans (h z.val z.property))

theorem size (h : 3 ≤ H) : 2 ≤ rows H ∧ (H+1 = 2*rows H ∨ H % 2 = 0 ∧ H = 2*rows H) := by
  unfold rows
  omega

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

/-- The goal is a corner, both axes vary, and X and Y lead towards it. -/
theorem shape (h : 3 ≤ H) : (∀ i, Varies (bypass H) i) ∧ AtCorner (bypass H) ∧
    ∀ c, c ∈ (bypass H).calls ↔ c = X ∨ c = Y := by
  have s := (size h).1
  have zero : pt 0 0 ∈ (bypass H).cells := mem_pt.mpr (by unfold Free; omega)
  have less : ∀ i, pt 0 0 i < (bypass H).goal i := by
    intro i
    rcases two i with rfl|rfl
    · show (0 : Int) < 2*rows H+2
      omega
    show (0 : Int) < rows H
    omega
  refine ⟨fun i => ⟨_,zero,Int.ne_of_lt (less i)⟩,fun i => .inl fun p hp => ?_,fun c => ?_⟩
  · have f := mem_cells.mp hp
    unfold Free at f
    rcases two i with rfl|rfl
    · show p 0 ≤ 2*rows H+2
      omega
    show p 1 ≤ rows H
    omega
  rw [mem_calls,sign_true.mpr ⟨_,zero,less c.1⟩]
  obtain ⟨i,b⟩ := c
  revert i b
  decide

theorem left_end (f : Free H x y) (g : ¬ Free H (x-1) y) : x % 2 = 0 := by
  obtain ⟨_,_,⟨rfl,_⟩|⟨lo,hi⟩|rfl⟩ := free_range f
  · rw [free_top] at f g
    omega
  · rw [free_row lo hi] at f g
    omega
  rw [free_last] at f g
  omega

theorem right_end (f : Free H x (rows H)) (g : ¬ Free H (x+1) (rows H)) : x = 2*rows H+2 := by
  rw [free_last] at f g
  omega

/-- Even columns run down to the last row. -/
theorem column (s : 2 ≤ rows H) (even : x % 2 = 0) (f : Free H x y) (g : ¬ Free H x (y+1)) :
    y = rows H := by
  obtain ⟨_,_,⟨rfl,_⟩|⟨lo,hi⟩|rfl⟩ := free_range f
  · rw [free_top] at f
    rw [free_row (by omega) (by omega)] at g
    omega
  · rw [free_row lo hi] at f
    by_cases last : y+1 = rows H
    · rw [last,free_last] at g
      omega
    rw [free_row (by omega) (by omega)] at g
    omega
  rfl

/-- Left, down, right solves every board of the family. -/
theorem short (h : 3 ≤ H) (f : Free H x y) :
    track (bypass H) (pt x y) [W,Y,X] = (bypass H).goal := by
  obtain ⟨a,e₁,_,f₁,g₁⟩ := slide_W f
  obtain ⟨b,e₂,_,f₂,g₂⟩ := slide_Y f₁
  obtain ⟨c,e₃,_,f₃,g₃⟩ := slide_X f₂
  show slide _ X (slide _ Y (slide _ W (pt x y))) = pt _ _
  rw [e₁,e₂,e₃]
  have down := column (size h).1 (left_end f₁ g₁) f₂ g₂
  subst down
  rw [right_end f₃ g₃]

/-- The alternating script of n calls that ends with X. -/
def alt : Nat → List (Call 2)
  | 0 => []
  | n+1 => (if n % 2 = 0 then X else Y) :: alt n

theorem alt_length (n : Nat) : (alt n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alt,List.length_cons,ih]

theorem alt_calls (n : Nat) : ∀ c ∈ alt n, c = X ∨ c = Y := by
  induction n with
  | zero => intro c h; cases h
  | succ n ih =>
    intro c h
    rcases List.mem_cons.mp h with e|h
    · rw [e]
      split
      · exact .inl rfl
      exact .inr rfl
    exact ih c h

theorem alt_odd (n : Nat) : alt (2*n+1) = X :: alt (2*n) := by
  rw [alt,if_pos (by omega)]

theorem alt_even (n : Nat) : alt (2*n+2) = Y :: X :: alt (2*n) := by
  rw [alt,if_neg (by omega),alt_odd]

/-- A call X ends in an even column, at the right end of a row, or at the goal. -/
theorem tip (lo : 0 ≤ y) (f : Free H x y) (g : ¬ Free H (x+1) y) :
    x = 2*rows H+2 ∧ y = rows H ∨ y < rows H ∧ (x % 2 = 0 ∨ x = 2*y+3) := by
  obtain ⟨_,_,⟨rfl,_⟩|⟨_,hi⟩|rfl⟩ := free_range f
  · omega
  · rw [free_row lo hi] at f g
    omega
  exact .inl ⟨right_end f g,rfl⟩

/-- The right ends of the last two rows before the corridor reach it. -/
theorem fall (lo : 0 ≤ y) (hi : y < rows H) (near : rows H ≤ y+2) :
    slide (bypass H) Y (pt (2*y+3) y) = pt (2*y+3) (rows H) := by
  by_cases last : y+1 = rows H
  · rw [← last]
    refine drop_one ?_ ?_
    · rw [last,free_last]; omega
    intro f
    have := (free_range f).2.2
    omega
  have e : y+2 = rows H := by omega
  rw [← e]
  refine drop_two ?_ ?_ ?_
  · rw [free_row (by omega) (by omega)]; omega
  · rw [e,free_last]; omega
  intro f
  have := (free_range f).2.2
  omega

/-- From the end of a call X, each pair YX gains a row or reaches the goal. -/
theorem settle (s : 2 ≤ rows H) (n : Nat) {x y : Int} (f : Free H x y) (g : ¬ Free H (x+1) y)
    (lo : 0 ≤ y) (near : x = 2*rows H+2 ∧ y = rows H ∨ 1 ≤ n ∧ rows H ≤ n+1+y) :
    track (bypass H) (pt x y) (alt (2*n)) = (bypass H).goal := by
  induction n generalizing x y with
  | zero =>
    have : x = 2*rows H+2 ∧ y = rows H := by omega
    rw [this.1,this.2]
    rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 from rfl,alt_even]
    show track _ (slide _ X (slide _ Y (pt x y))) (alt (2*n)) = _
    have finish : ∀ {x}, slide (bypass H) Y (pt x y) = pt x (rows H) → Free H x (rows H) →
        track (bypass H) (slide (bypass H) X (slide (bypass H) Y (pt x y))) (alt (2*n)) =
          (bypass H).goal := by
      intro x e f
      obtain ⟨u,e',_,f',g'⟩ := slide_X f
      rw [e,e']
      exact ih f' g' (by omega) (.inl ⟨right_end f' g',rfl⟩)
    rcases tip lo f g with ⟨rfl,rfl⟩|⟨hi,even|rfl⟩
    · refine finish (rest fun f => ?_) f
      have := (free_range f).2.2
      omega
    · obtain ⟨v,e,_,f',g'⟩ := slide_Y f
      have := column s even f' g'
      subst this
      exact finish e f'
    by_cases last : rows H ≤ y+2
    · refine finish (fall lo hi last) ?_
      rw [free_last]
      omega
    have a : Free H (2*y+3) (y+1) := by rw [free_row (by omega) (by omega)]; omega
    have b : ¬ Free H (2*y+3) (y+2) := by rw [free_row (by omega) (by omega)]; omega
    obtain ⟨u,e,_,f',g'⟩ := slide_X a
    rw [drop_one a b,e]
    exact ih f' g' (by omega) (.inr (by omega))

/-- The alternating script of H calls solves the board. -/
theorem forward (h : 3 ≤ H) (f : Free H x y) :
    track (bypass H) (pt x y) (alt H) = (bypass H).goal := by
  obtain ⟨s,odd|even⟩ := size h
  · have e : H = 2*(rows H-1)+1 := by omega
    rw [show alt H = X :: alt (2*(rows H-1)) from (congrArg alt e).trans (alt_odd _)]
    obtain ⟨u,e₁,_,f₁,g₁⟩ := slide_X f
    show track _ (slide _ X (pt x y)) _ = _
    rw [e₁]
    have := (free_range f).2.2
    exact settle s _ f₁ g₁ (by omega) (.inr (by omega))
  have e : H = 2*(rows H-1)+2 := by omega
  rw [show alt H = Y :: X :: alt (2*(rows H-1)) from (congrArg alt e).trans (alt_even _)]
  obtain ⟨v,e₁,_,f₁,g₁⟩ := slide_Y f
  obtain ⟨u,e₂,_,f₂,g₂⟩ := slide_X f₁
  show track _ (slide _ X (slide _ Y (pt x y))) _ = _
  rw [e₁,e₂]
  have lo : 0 ≤ v := by
    rcases (free_range f₁).2.2 with ⟨rfl,_⟩|⟨lo,_⟩|rfl
    · rw [free_top] at f₁
      rw [free_row (by omega) (by omega)] at g₁
      omega
    · exact lo
    omega
  exact settle s _ f₂ g₂ lo (.inr (by omega))

/-! ## No shorter script without a retreat -/

/-- Cells of the forced route, with n calls still to make. -/
inductive Late (H : Nat) : Nat → Int → Int → Prop
  | any {x y : Int} : Late H 0 x y
  | start {n : Nat} : n+1 = 2*rows H → Late H n 1 0
  | above {n : Nat} : n = 2*rows H → Late H n 1 (-1)
  | tip {n : Nat} {x y : Int} : x = 2*y+3 → 0 ≤ y → y+2 ≤ rows H → n+2*y+2 = 2*rows H → Late H n x y
  | gap {n : Nat} {x y : Int} : x = 2*y+1 → 1 ≤ y → y+2 ≤ rows H → n+2*y+1 = 2*rows H → Late H n x y
  | last {n : Nat} {x y : Int} : x+1 = 2*rows H → y = rows H → n = 1 → Late H n x y

/-- One call towards the goal makes at most one step of this route. -/
theorem late_step (s : 2 ≤ rows H) (f : Free H x y) {n : Nat} (l : Late H (n+1) x y) {c : Call 2}
    (hc : c = X ∨ c = Y) : ∃ u v, slide (bypass H) c (pt x y) = pt u v ∧ Free H u v ∧
      (Late H n u v ∨ Late H (n+1) u v) := by
  rcases hc with rfl|rfl
  · obtain ⟨u,e,le,g,b⟩ := slide_X f
    refine ⟨u,y,e,g,?_⟩
    cases l with
    | start l =>
      rw [free_row (by omega) (by omega)] at g b
      exact .inl (.tip (by omega) (by omega) (by omega) (by omega))
    | above l =>
      rw [free_top] at g b
      have : u = 1 := by omega
      exact .inr (this ▸ .above l)
    | tip l lo hi len =>
      rw [free_row (by omega) (by omega)] at g b
      exact .inr (.tip (by omega) lo hi len)
    | gap l lo hi len =>
      rw [free_row (by omega) (by omega)] at g b
      exact .inl (.tip (by omega) (by omega) (by omega) (by omega))
    | last l h one =>
      have : n = 0 := by omega
      exact .inl (this ▸ .any)
  cases l with
  | start l =>
    refine ⟨1,0,rest ?_,f,.inr (.start l)⟩
    rw [free_row (by omega) (by omega)]
    omega
  | above l =>
    have a : Free H 1 (-1+1) := (free_row (by omega) (by omega)).mpr (by omega)
    refine ⟨1,-1+1,drop_one a ?_,a,.inl (.start (by omega))⟩
    rw [free_row (by omega) (by omega)]
    omega
  | tip l lo hi len =>
    subst l
    by_cases last : rows H ≤ y+2
    · exact ⟨_,_,fall lo (by omega) last,free_last.mpr (by omega),
        .inl (.last (by omega) rfl (by omega))⟩
    have a : Free H (2*y+3) (y+1) := by rw [free_row (by omega) (by omega)]; omega
    have b : ¬ Free H (2*y+3) (y+2) := by rw [free_row (by omega) (by omega)]; omega
    exact ⟨_,_,drop_one a b,a,.inl (.gap (by omega) (by omega) (by omega) (by omega))⟩
  | gap l lo hi len =>
    refine ⟨x,y,rest ?_,f,.inr (.gap l lo hi len)⟩
    rw [free_row (by omega) (by omega)]
    omega
  | last l h one =>
    refine ⟨x,y,rest fun f => ?_,f,.inr (.last l h one)⟩
    have := (free_range f).2.2
    omega

theorem late_length (s : 2 ≤ rows H) {w : List (Call 2)} (sub : ∀ c ∈ w, c = X ∨ c = Y) {n : Nat}
    (f : Free H x y) (l : Late H n x y) (win : track (bypass H) (pt x y) w = (bypass H).goal) :
    n ≤ w.length := by
  induction w generalizing n x y with
  | nil =>
    have a : x = 2*rows H+2 := congrFun win 0
    have b : y = rows H := congrFun win 1
    rw [List.length_nil]
    cases l <;> omega
  | cons c w ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨u,v,e,g,m⟩ := late_step s f l (sub c (List.mem_cons_self _ _))
      have win : track (bypass H) (slide (bypass H) c (pt x y)) w = (bypass H).goal := win
      rw [e] at win
      have rest := fun c hc => sub c (List.mem_cons_of_mem _ hc)
      rcases m with m|m
      · exact Nat.succ_le_succ (ih rest g m win)
      exact Nat.le_succ_of_le (ih rest g m win)

/-- Without X to the left or up the page, H calls are needed. -/
theorem least (h : 3 ≤ H) {w : List (Call 2)} (sub : ∀ c ∈ w, c = X ∨ c = Y)
    (win : ∀ p ∈ (bypass H).cells, track (bypass H) p w = (bypass H).goal) : H ≤ w.length := by
  obtain ⟨s,odd|even⟩ := size h
  · have f : Free H 1 0 := by unfold Free; omega
    have := late_length s sub f (n:=H) (.start (by omega)) (win _ (mem_pt.mpr f))
    exact this
  have f : Free H 1 (-1) := by unfold Free; omega
  exact late_length s sub f (.above even.2) (win _ (mem_pt.mpr f))

/-- For every H from 3 on and every number k of lost calls, the cheapest
script costs min(3(k+1),H+2k). Repeating the shortcut is best up to
k = H-3, and the alternating route is best from there on. -/
theorem price (h : 3 ≤ H) (k : Nat) :
    CornerSlope.Shortest (bypass H).step (bypass H).home k (min (3*(k+1)) (H+2*k)) := by
  obtain ⟨vary,at',calls⟩ := shape h
  have := planar_price (w:=alt H) vary at' (fun c hc => (calls c).mpr (alt_calls H c hc))
    (solves_track.mpr fun p hp => pt_eta p ▸ forward h (mem_cells.mp hp)) ?_
    (solves_track.mpr fun p hp => pt_eta p ▸ short h (mem_cells.mp hp)) k
  · rwa [alt_length] at this
  intro u sub win
  rw [alt_length]
  exact least h (fun c hc => (calls c).mp (sub hc)) (solves_track.mp win)

end BypassBoard
