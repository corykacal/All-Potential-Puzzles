import Init

/-!
Four labelled strands with two single-use crossings. A trace is built from
adjacent transpositions, with both directions allowed for each label pair.
This file concerns crossing order only, independently of braid equivalence.
-/
namespace BlockOrder

inductive Strand where
  | L | X | Y | R
  deriving DecidableEq
inductive Event where
  | XY | LX | YR | LR
  deriving DecidableEq
open Strand Event

inductive Pair : Strand → Strand → Event → Prop where
  | xy : Pair X Y XY
  | yx : Pair Y X XY
  | lx : Pair L X LX
  | xl : Pair X L LX
  | yr : Pair Y R YR
  | ry : Pair R Y YR
  | lr : Pair L R LR
  | rl : Pair R L LR

abbrev Row := Strand × Strand × Strand × Strand

inductive Trace : Row → List Event → Row → Prop where
  | nil (p) : Trace p [] p
  | left {a b c d e w q} : Pair a b e → Trace (b,a,c,d) w q →
      Trace (a,b,c,d) (e :: w) q
  | middle {a b c d e w q} : Pair b c e → Trace (a,c,b,d) w q →
      Trace (a,b,c,d) (e :: w) q
  | right {a b c d e w q} : Pair c d e → Trace (a,b,d,c) w q →
      Trace (a,b,c,d) (e :: w) q

def exchange : Row → Row
  | (a,b,c,d) => (a,c,b,d)

def turns : Nat → Row → Row
  | 0, p => p
  | n+1, p => turns n (exchange p)

theorem turns_succ (n : Nat) (p : Row) : turns (n+1) p = exchange (turns n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ _ ih => exact ih (exchange p)

theorem turns_even (n : Nat) (p : Row) : turns (2*n) p = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, turns_succ, turns_succ, ih]; rfl

theorem turns_odd (n : Nat) (p : Row) : turns (2*n+1) p = exchange p := by
  rw [turns_succ,turns_even]

def start (r : Nat) := turns r (L,X,Y,R)
def finish (s : Nat) := turns s (X,L,R,Y)

variable {p q : Row} {w : List Event}

private theorem afterBoth
    (hp : p = (X,L,R,Y) ∨ p = (X,R,L,Y))
    (h : Trace p w q) (hx : w.count LX = 0) (hy : w.count YR = 0) :
    w.count XY = 0 ∧ w = List.replicate (w.count LR) LR ∧ q = turns (w.count LR) p := by
  induction w generalizing p with
  | nil => cases h; exact ⟨rfl,rfl,rfl⟩
  | cons e w ih =>
    rcases hp with rfl | rfl <;> cases h <;> rename_i pair tail <;> cases pair <;>
      simp [List.count_cons,List.replicate_succ,turns,exchange] at hx hy ⊢
    · exact ih (.inr rfl) tail hx hy
    · exact ih (.inl rfl) tail hx hy

private theorem afterLeft
    (h : Trace (X,L,Y,R) w q) (hx : w.count LX = 0) (hy : w.count YR = 1) :
    w.count XY = 0 ∧ w = YR :: List.replicate (w.count LR) LR ∧ q = finish (w.count LR) := by
  cases h with
  | nil => simp at hy
  | left pair tail | middle pair tail | right pair tail =>
    cases pair <;> simp [List.count_cons] at hx hy ⊢ <;>
      exact afterBoth (.inl rfl) tail hx hy

private theorem afterRight
    (h : Trace (L,X,R,Y) w q) (hx : w.count LX = 1) (hy : w.count YR = 0) :
    w.count XY = 0 ∧ w = LX :: List.replicate (w.count LR) LR ∧ q = finish (w.count LR) := by
  cases h with
  | nil => simp at hx
  | left pair tail | middle pair tail | right pair tail =>
    cases pair <;> simp [List.count_cons] at hx hy ⊢ <;>
      exact afterBoth (.inl rfl) tail hx hy

def Blocks (w : List Event) (r s : Nat) : Prop :=
  w = List.replicate r XY ++ LX :: YR :: List.replicate s LR ∨
  w = List.replicate r XY ++ YR :: LX :: List.replicate s LR

theorem start_succ (r : Nat) : start (r+1) = exchange (start r) := turns_succ _ _

private theorem moreXY {r s : Nat} (h : Blocks w r s) : Blocks (XY :: w) (r+1) s := by
  simpa [Blocks,List.replicate_succ] using h

/-- The number of XY swaps determines the permitted start. The number
of LR swaps determines the final row. Only the two single-use events can change order. -/
theorem inventory
    (hp : p = (L,X,Y,R) ∨ p = (L,Y,X,R))
    (h : Trace p w q) (hx : w.count LX = 1) (hy : w.count YR = 1) :
    p = start (w.count XY) ∧ q = finish (w.count LR) ∧ Blocks w (w.count XY) (w.count LR) := by
  induction w generalizing p with
  | nil => simp at hx
  | cons e w ih =>
    rcases hp with rfl | rfl <;> cases h <;> rename_i pair tail <;> cases pair <;>
      simp [List.count_cons] at hx hy ⊢
    · obtain ⟨hz,hw,hq⟩ := afterLeft tail hx hy
      rw [hz]
      exact ⟨rfl,hq,.inl (congrArg (List.cons LX) hw)⟩
    · obtain ⟨hp,hq,hb⟩ := ih (.inr rfl) tail hx hy
      rw [start_succ,← hp]
      exact ⟨rfl,hq,moreXY hb⟩
    · obtain ⟨hz,hw,hq⟩ := afterRight tail hx hy
      rw [hz]
      exact ⟨rfl,hq,.inr (congrArg (List.cons YR) hw)⟩
    · obtain ⟨hp,hq,hb⟩ := ih (.inl rfl) tail hx hy
      rw [start_succ,← hp]
      exact ⟨rfl,hq,moreXY hb⟩

theorem start_cases (r : Nat) : start r = (L,X,Y,R) ∨ start r = (L,Y,X,R) := by
  induction r with
  | zero => exact .inl rfl
  | succ r ih =>
    rw [start_succ]
    rcases ih with h | h <;> rw [h]
    · exact .inr rfl
    · exact .inl rfl

private theorem rightRun (s : Nat) (hp : p = (X,L,R,Y) ∨ p = (X,R,L,Y)) :
    Trace p (List.replicate s LR) (turns s p) := by
  induction s generalizing p with
  | zero => exact .nil _
  | succ s ih =>
    rw [List.replicate_succ,turns]
    rcases hp with rfl | rfl
    · exact .middle .lr (ih (.inr rfl))
    · exact .middle .rl (ih (.inl rfl))

private theorem leftRun (r : Nat) (h : Trace (L,X,Y,R) w q) :
    Trace (start r) (List.replicate r XY ++ w) q := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,start_succ]
    rcases start_cases r with hp | hp <;> rw [hp] at ih ⊢
    · exact .middle .yx ih
    · exact .middle .xy ih

/-- Both middle orders really work at every pair of counts. -/
theorem realize {r s : Nat} (h : Blocks w r s) : Trace (start r) w (finish s) := by
  have tail : Trace (X,L,R,Y) (List.replicate s LR) (finish s) := rightRun s (.inl rfl)
  rcases h with rfl | rfl
  · exact leftRun r (.left .lx (.right .yr tail))
  · exact leftRun r (.right .yr (.left .lx tail))

/-! Signed inventory. A crossing on any other pair, including any
extra strand, has first component none. Either sign convention is valid. -/
abbrev Signed := Option Event × Bool

def balance (sign : Event → Bool) (e : Event) : List Signed → Int
  | [] => 0
  | (f,b) :: w =>
      (if f = some e then (if b = sign e then 1 else -1) else 0) + balance sign e w

def score (sign : Event → Bool) (v : List Signed) : Int :=
  balance sign LX v + balance sign YR v + balance sign XY v + balance sign LR v

def mark (sign : Event → Bool) (e : Event) : Signed := (some e, sign e)

def read (v : List Signed) := v.filterMap Prod.fst

private theorem scoreBound (sign : Event → Bool) (v : List Signed) :
    score sign v ≤ (v.length : Int) ∧
    (score sign v = (v.length : Int) → v = (read v).map (mark sign)) := by
  induction v with
  | nil => exact ⟨Int.le_refl _, fun _ => rfl⟩
  | cons a v ih =>
    obtain ⟨bound,eq⟩ := ih
    rcases a with ⟨_|e,b⟩
    · have h : score sign ((none,b)::v) = score sign v := by simp [score,balance]
      rw [h,List.length_cons]
      constructor <;> omega
    · by_cases hb : b = sign e
      · subst b
        have h : score sign (mark sign e :: v) = 1 + score sign v := by
          cases e <;> simp [score,balance,mark] <;> omega
        change score sign (mark sign e :: v) ≤ _ ∧ (score sign (mark sign e :: v) = _ → _)
        rw [h,List.length_cons]
        refine ⟨by omega, fun _ => ?_⟩
        exact congrArg (List.cons (mark sign e)) (eq (by omega))
      · have h : score sign ((some e,b)::v) = -1 + score sign v := by
          cases e <;> simp [score,balance,hb] <;> omega
        rw [h,List.length_cons]
        constructor <;> omega

private theorem marked_balance (sign : Event → Bool) (w : List Event) (e : Event) :
    balance sign e (w.map (mark sign)) = (w.count e : Int) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    by_cases hf : f = e
    · subst f
      simp [mark,balance,List.count_cons] at ih ⊢
      omega
    · simp [mark,balance,List.count_cons,hf] at ih ⊢
      exact ih

variable {sign : Event → Bool} {v : List Signed} {r s : Nat}

/-- Meeting the length budget and the four signed counts leaves no
room for extra pairs or any crossings of the wrong sign. -/
theorem saturation
    (hlen : v.length ≤ r + s + 2)
    (x : balance sign LX v = 1) (y : balance sign YR v = 1)
    (u : balance sign XY v = (r : Int)) (z : balance sign LR v = (s : Int)) :
    v.length = r + s + 2 ∧ v = (read v).map (mark sign) ∧
    (read v).count LX = 1 ∧ (read v).count YR = 1 ∧
    (read v).count XY = r ∧ (read v).count LR = s := by
  have total : score sign v = (r : Int) + s + 2 := by unfold score; omega
  obtain ⟨b,eq⟩ := scoreBound sign v
  have ok := eq (by omega)
  refine ⟨by omega, ok, ?_⟩
  rw [ok,marked_balance] at x y u z
  omega

/-- A signed list with this inventory has exactly the two block orders
when its surviving events are adjacent swaps. The guarded premise 'adj'
only requires a four-strand trace after excluding all extra pairs. -/
theorem signed_inventory
    (hp : p = (L,X,Y,R) ∨ p = (L,Y,X,R))
    (adj : ∀ w, v = w.map (mark sign) → Trace p w q)
    (hlen : v.length ≤ r + s + 2)
    (x : balance sign LX v = 1) (y : balance sign YR v = 1)
    (u : balance sign XY v = (r : Int)) (z : balance sign LR v = (s : Int)) :
    v.length = r + s + 2 ∧ p = start r ∧ q = finish s ∧
    v = (read v).map (mark sign) ∧ Blocks (read v) r s := by
  obtain ⟨len,ok,hx,hy,hr,hs⟩ := saturation hlen x y u z
  have ordered := inventory hp (adj _ ok) hx hy
  rw [hr,hs] at ordered
  exact ⟨len,ordered.1,ordered.2.1,ok,ordered.2.2⟩

end BlockOrder
