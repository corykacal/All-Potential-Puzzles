/-!
The corner theorem of research/tilt/tilt_corner.md for actual boards. Append to
CornerSlope.lean, CornerBlock.lean and LatticeBoard.lean, in this order, and
check with Lean 4.12 and --stdin.

CornerBlock.lean assumes that repeated calls on one axis act like the last
one, that each axis has its own deficit, and that forward calls keep the
goal. All three follow from full slides on a board with two axes.
-/
namespace PlanarBoard
open LatticeBoard

variable {d : Nat} {B : Board d} {c e : Call d} {p q r : Point d}

/-! ## Repeated calls on one axis -/

theorem next_back (c : Call d) (p : Point d) : next (back c) (next c p) = p := by
  funext i
  by_cases h : i = c.1
  · subst h
    rw [show c.1 = (back c).1 from rfl,next_same,show (back c).1 = c.1 from rfl,next_same]
    unfold back unit
    cases c.2 <;> simp <;> omega
  rw [next_other (c:=back c) h,next_other h]

/-- Sliding forth and then back ends where sliding back alone ends. -/
theorem return_slide (h : Slides B c p q) (hp : p ∈ B.cells) (b : Slides B (back c) p r) :
    Slides B (back c) q r := by
  induction h with
  | stop => exact b
  | move open' _ ih =>
    refine ih open' (.move ?_ ?_)
    · rw [next_back]; exact hp
    rw [next_back]
    exact b

theorem absorb {x : B.Cell} (ax : c.1 = e.1) : B.step (B.step x c) e = B.step x e := by
  by_cases s : c.2 = e.2
  · rw [show c = e from Prod.ext ax s]
    exact idle_iff.mpr (slide_spec B e x.val).blocked
  have eq : e = back c := Prod.ext ax.symm (by
    show e.2 = !c.2
    revert s
    cases c.2 <;> cases e.2 <;> simp)
  rw [eq,step_iff]
  exact return_slide (slide_spec B c x.val) x.property (slide_spec B (back c) x.val)

theorem solves_iff {w : List (Call d)} :
    CornerSlope.Robust B.step B.home 0 w ↔ ∀ x, CornerSlope.run B.step x w = B.home := by
  constructor
  · exact fun h x => h x w (.refl _) (Nat.le_refl _)
  intro h x v sub len
  rw [sub.eq_of_length_le len]
  exact h x

/-! ## Two axes -/

def axis (a : Bool) : Fin 2 := if a then 1 else 0

theorem axis_back (i : Fin 2) : axis (decide (i = 1)) = i := by
  revert i
  decide

/-- Translate to the commands of CornerBlock.lean. True means forward. -/
def call (B : Board 2) (c : CornerBlock.Cmd) : Call 2 :=
  (axis c.1,if c.2 then B.sign (axis c.1) else !B.sign (axis c.1))

def cmd (B : Board 2) (e : Call 2) : CornerBlock.Cmd := (decide (e.1 = 1),e.2 == B.sign e.1)

variable {B : Board 2}

theorem call_cmd (e : Call 2) : call B (cmd B e) = e := by
  obtain ⟨i,s⟩ := e
  have ax := axis_back i
  refine Prod.ext ax ?_
  show (if s == B.sign i then B.sign (axis (decide (i = 1))) else !B.sign (axis (decide (i = 1)))) = s
  rw [ax]
  cases s <;> cases B.sign i <;> rfl

theorem cmd_call (c : CornerBlock.Cmd) : cmd B (call B c) = c := by
  obtain ⟨a,s⟩ := c
  refine Prod.ext (by cases a <;> rfl) ?_
  show ((if s then B.sign (axis a) else !B.sign (axis a)) == B.sign (axis a)) = s
  cases s <;> cases B.sign (axis a) <;> rfl

def turn (B : Board 2) (x : B.Cell) (c : CornerBlock.Cmd) : B.Cell := B.step x (call B c)

theorem run_turn (x : B.Cell) (w : CornerBlock.Word) :
    CornerBlock.run (turn B) x w = CornerSlope.run B.step x (w.map (call B)) := by
  induction w generalizing x with
  | nil => rfl
  | cons c _ ih => exact ih _

theorem back_again (w : List (Call 2)) : (w.map (cmd B)).map (call B) = w := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id w]
  exact List.map_congr_left fun e _ => call_cmd e

theorem robust_turn {k : Nat} {w : List (Call 2)} :
    CornerBlock.Robust (turn B) B.home k (w.map (cmd B)) ↔ CornerSlope.Robust B.step B.home k w := by
  constructor
  · intro h x v sub len
    have := h (v.map (cmd B)) (sub.map _) (by simpa using len) x
    rwa [run_turn,back_again] at this
  intro h v sub len x
  obtain ⟨u,hu,rfl⟩ := List.sublist_map_iff.mp sub
  rw [run_turn,back_again]
  exact h x u hu (by simpa using len)

theorem robust_call {k : Nat} {w : CornerBlock.Word} :
    CornerSlope.Robust B.step B.home k (w.map (call B)) ↔ CornerBlock.Robust (turn B) B.home k w := by
  rw [← robust_turn,List.map_map]
  have : w.map (cmd B ∘ call B) = w := by
    conv => rhs; rw [← List.map_id w]
    exact List.map_congr_left fun c _ => cmd_call c
  rw [this]

theorem forward_call (a : Bool) : call B (a,true) = (axis a,B.sign (axis a)) := rfl

theorem corner (vary : ∀ i, Varies B i) (at' : AtCorner B) :
    ∃ b : CornerBlock.Corner (turn B) B.home, CornerBlock.Holds (turn B) B.home ∧
      b.below = fun a x => Past (call B (a,true)) x.val B.goal := by
  have mem : ∀ a, call B (a,true) ∈ B.calls := fun a => mem_calls.mpr rfl
  refine ⟨⟨?_,fun a x => Past (call B (a,true)) x.val B.goal,?_,?_,?_⟩,?_,rfl⟩
  · intro x c e ax
    exact absorb (show axis c.1 = axis e.1 from congrArg axis ax)
  · intro a
    obtain ⟨p,hp,low⟩ := needs_sign (vary (axis a))
    exact ⟨⟨p,hp⟩,low⟩
  · intro x a c ne low
    refine persist (fun e => ne ?_) low (slide_spec B (call B c) x.val)
    rw [← cmd_call (B:=B) c,e,cmd_call]
  · intro x
    constructor
    · intro high
      refine Subtype.ext (funext fun i => ?_)
      have one := settled at' (mem (decide (i = 1))) x.property (high _)
      rw [show (call B (decide (i = 1),true)).1 = i from axis_back i] at one
      exact one
    rintro rfl a
    exact past_irrefl _ _
  intro a
  refine idle_iff.mpr fun open' => at_most at' (mem a) open' (past_next _ _)

theorem positive_iff {w : List (Call 2)} :
    CornerBlock.Positive (w.map (cmd B)) ↔ w ⊆ B.calls := by
  constructor
  · intro h e he
    have := h _ (List.mem_map_of_mem _ he)
    exact mem_calls.mpr (beq_iff_eq _ _ |>.mp this)
  intro h c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact (beq_iff_eq _ _).mpr (mem_calls.mp (h he))

theorem solves_turn {w : CornerBlock.Word} :
    CornerBlock.Solves (turn B) B.home w ↔ CornerSlope.Robust B.step B.home 0 (w.map (call B)) := by
  rw [solves_iff]
  exact forall_congr' fun x => by rw [run_turn]

/-- Below three calls per loss a script hides an ordinary forward solution. -/
theorem planar_lower (vary : ∀ i, Varies B i) (at' : AtCorner B) {H k : Nat}
    (floor : ∀ u, u ⊆ B.calls → CornerSlope.Robust B.step B.home 0 u → H ≤ u.length)
    {w : List (Call 2)} (h : CornerSlope.Robust B.step B.home k w) :
    min (3*(k+1)) (H+2*k) ≤ w.length := by
  obtain ⟨b,_,_⟩ := corner vary at'
  have := CornerBlock.corner_lower b (robust_turn.mpr h) (H:=H) (by
    intro u pos win
    have sub : u.map (call B) ⊆ B.calls := by
      intro e he
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
      rw [mem_calls]
      show (if c.2 then B.sign (axis c.1) else !B.sign (axis c.1)) = B.sign (axis c.1)
      rw [pos c hc,if_pos rfl]
    have := floor _ sub (solves_turn.mp win)
    rwa [List.length_map] at this)
  rwa [List.length_map] at this

/-- Two more calls for each loss are always enough. -/
theorem planar_upper (vary : ∀ i, Varies B i) (at' : AtCorner B) {w : List (Call 2)}
    (pos : w ⊆ B.calls) (win : CornerSlope.Robust B.step B.home 0 w) (k : Nat) :
    ∃ u, CornerSlope.Robust B.step B.home k u ∧ u.length = w.length+2*k := by
  obtain ⟨b,hold,_⟩ := corner vary at'
  obtain ⟨u,len,safe⟩ := CornerBlock.positive_upper b hold (positive_iff.mpr pos)
    (solves_turn.mpr (by rwa [back_again])) k
  exact ⟨u.map (call B),robust_call.mpr safe,by rw [List.length_map,len,List.length_map]⟩

/-- The exact price when some three calls solve the board. Here w is a
shortest solution among scripts that only move towards the goal. -/
theorem planar_price (vary : ∀ i, Varies B i) (at' : AtCorner B) {w : List (Call 2)}
    (pos : w ⊆ B.calls) (win : CornerSlope.Robust B.step B.home 0 w)
    (least : ∀ u, u ⊆ B.calls → CornerSlope.Robust B.step B.home 0 u → w.length ≤ u.length)
    {a b c : Call 2} (three : CornerSlope.Robust B.step B.home 0 [a,b,c]) (k : Nat) :
    CornerSlope.Shortest B.step B.home k (min (3*(k+1)) (w.length+2*k)) := by
  refine ⟨?_,fun u h => planar_lower vary at' least h⟩
  by_cases le : 3*(k+1) ≤ w.length+2*k
  · obtain ⟨corner,_,_⟩ := corner vary at'
    obtain ⟨u,len,safe⟩ := CornerBlock.triple_upper (CornerBlock.stop_law corner)
      (cmd B a) (cmd B b) (cmd B c)
      (solves_turn.mpr (by simpa only [List.map_cons,List.map_nil,call_cmd] using three)) k
    exact ⟨u.map (call B),robust_call.mpr safe,by rw [List.length_map,len]; omega⟩
  obtain ⟨u,safe,len⟩ := planar_upper vary at' pos win k
  exact ⟨u,safe,by omega⟩

/-- No script of forward calls at all. Then three calls per loss are needed. -/
theorem planar_blocked (vary : ∀ i, Varies B i) (at' : AtCorner B)
    (none : ∀ u, u ⊆ B.calls → ¬ CornerSlope.Robust B.step B.home 0 u) {k : Nat}
    {w : List (Call 2)} (h : CornerSlope.Robust B.step B.home k w) : 3*(k+1) ≤ w.length := by
  have := planar_lower vary at' (H:=3*(k+1)) (fun u pos win => absurd win (none u pos)) h
  omega

/-! ## One budget decides them all -/

/-- Some shortest ordinary solution of length L only moves towards a corner. -/
def Forward (B : Board 2) (L : Nat) :=
  AtCorner B ∧ ∃ w, w ⊆ B.calls ∧ CornerSlope.Robust B.step B.home 0 w ∧ w.length = L

theorem forward_price (vary : ∀ i, Varies B i) {L : Nat}
    (best : CornerSlope.Shortest B.step B.home 0 L) (f : Forward B L) (k : Nat) :
    CornerSlope.Shortest B.step B.home k (L+2*k) := by
  obtain ⟨at',w,pos,win,rfl⟩ := f
  have := at_least vary win
  exact ⟨planar_upper vary at' pos win k,fun u h => two_more (by omega) best.2 h⟩

/-- The price is L+2k for every k exactly when it is so for k = L-2, and
exactly when some best ordinary solution only moves towards the goal. -/
theorem one_budget (vary : ∀ i, Varies B i) {L : Nat}
    (best : CornerSlope.Shortest B.step B.home 0 L) :
    ((∀ k, CornerSlope.Shortest B.step B.home k (L+2*k)) ↔ Forward B L) ∧
    (CornerSlope.Shortest B.step B.home (L-2) (L+2*(L-2)) ↔ Forward B L) := by
  have back : CornerSlope.Shortest B.step B.home (L-2) (L+2*(L-2)) → Forward B L := by
    rintro ⟨⟨w,h,len⟩,_⟩
    obtain ⟨⟨u,win,eq⟩,least⟩ := best
    have two := at_least vary win
    by_cases at' : AtCorner B
    · refine ⟨at',Classical.byContradiction fun none => ?_⟩
      have := planar_lower vary at' (H:=L+1) (fun v pos win => ?_) h
      · omega
      have := least v win
      have : v.length ≠ L := fun e => none ⟨v,pos,win,e⟩
      omega
    have := not_corner vary at' h
    omega
  exact ⟨⟨fun all => back (all _),forward_price vary best⟩,back,fun f => forward_price vary best f _⟩

end PlanarBoard
