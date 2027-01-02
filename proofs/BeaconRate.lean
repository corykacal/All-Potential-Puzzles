/-!
Backward thresholds for the twelve-chamber Blind Beacon board.
See research/tilt/beacon_rate.md. Check after BlindTilt.lean in the same input.
The physical input is the finite transition table, in lexicographic
order of open coordinates. Commands 0,...,5 are X,x,Y,y,Z,z.
-/
namespace BeaconRate

open BlindTilt

abbrev Cell := Fin 12
abbrev Cmd := Fin 6
abbrev Word := List Cmd
abbrev Levels := Cell → Nat
abbrev Group := Cell → Bool

def row {α : Type} (a b c d e f g h i j k l : α) (u : Cell) : α :=
  match u.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  | 6 => g | 7 => h | 8 => i | 9 => j | 10 => k | _ => l

def step (i : Cell) (a : Cmd) : Cell :=
  match a.val with
  | 0 => row 8 6 2 3 4 8 6 9 8 9 10 11 i
  | 1 => row 0 1 2 3 4 0 1 7 0 7 10 11 i
  | 2 => row 0 4 4 3 4 7 6 7 11 11 10 11 i
  | 3 => row 0 1 1 3 1 5 6 5 8 8 10 8 i
  | 4 => row 1 1 2 4 4 6 6 7 8 10 10 11 i
  | _ => row 0 0 2 3 3 5 5 7 8 9 9 11 i

def goal (i : Cell) := i = 10
def start (_ : Cell) := True

def seed (K : Nat) (i : Cell) := if i = 10 then K else 0

def pull (d : Levels) (a : Cmd) (i : Cell) := min (d i + 1) (d (step i a))

/-- Updates read the commands backwards. -/
def follow (d : Levels) : Word → Levels
  | [] => d
  | a::w => follow (pull d a) w

def Full (K : Nat) (d : Levels) := ∀ i, K ≤ d i

variable {d : Levels} {K k n : Nat} {a : Cmd} {u v w : Word}

theorem follow_append (d : Levels) (u v : Word) :
    follow d (u ++ v) = follow (follow d u) v := by
  induction u generalizing d with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem threshold (w : Word) (j : Nat) (le : j < K) (i : Cell) :
    Safe step goal w j i ↔ j < follow (seed K) w.reverse i := by
  induction w generalizing j i with
  | nil =>
    rw [finish]
    simp only [List.reverse_nil,follow,seed,goal]
    split <;> simp_all
  | cons a w ih =>
    rw [backward,List.reverse_cons,follow_append,follow,follow,pull,Nat.lt_min,ih _ le]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_pos,true_implies,Nat.succ_sub_one,Nat.succ_lt_succ_iff]
      rw [ih j (by omega),and_comm]

theorem robust_iff (k : Nat) (w : Word) :
    Robust step start goal k w ↔ Full (k+1) (follow (seed (k+1)) w.reverse) := by
  rw [backward_test]
  simp only [start,true_implies,threshold _ _ (Nat.lt_succ_self k)]
  rfl

/-! A set of chambers can increase its maximum only on a command
that exits it. Allow also exits to a fixed set known to have value zero. -/

def region (xs : List Cell) : Group := fun i => decide (i ∈ xs)
def noneHere : Group := fun _ => false
def D := region [0,1,2,3,4,8,11]
def E := region [0,3,5,7,8,9,10,11]

def Bound (g : Group) (d : Levels) (n : Nat) :=
  ∀ i, g i = true → d i ≤ n

def Exits (g z : Group) (charge : Cmd → Bool) :=
  ∀ a i, g i = true → charge a = false →
    g (step i a) = true ∨ z (step i a) = true

def During (P : Levels → Prop) (d : Levels) : Word → Prop
  | [] => P d
  | a::w => P d ∧ During P (pull d a) w

theorem ending {P : Levels → Prop} (h : During P d w) : P (follow d w) := by
  induction w generalizing d with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem first_exit (P : Levels → Prop) (h : P d) (lost : ¬ P (follow d w)) :
    ∃ u a v, w = u ++ a::v ∧ During P d u ∧ ¬ P (pull (follow d u) a) := by
  induction w generalizing d with
  | nil => exact (lost h).elim
  | cons a w ih =>
    by_cases p : P (pull d a)
    · obtain ⟨l,b,r,e,f,g⟩ := ih p lost
      exact ⟨a::l,b,r,by rw [e]; rfl,⟨h,f⟩,g⟩
    exact ⟨[],a,w,rfl,h,p⟩

theorem one_step {g z : Group} {charge : Cmd → Bool}
    (rule : Exits g z charge) (h : Bound g d n) (hz : Bound z d 0) (a : Cmd) :
    Bound g (pull d a) (n + if charge a then 1 else 0) := by
  intro i mem
  unfold pull
  split
  · have := h i mem
    omega
  rename_i off
  have no : charge a = false := by simpa using off
  rcases rule a i mem no with y|y
  · exact Nat.le_trans (Nat.min_le_right _ _) (h _ y)
  have := hz _ y
  omega

theorem charged {g z : Group} {charge : Cmd → Bool} {P : Levels → Prop}
    (rule : Exits g z charge) (h : Bound g d n) (ok : During P d w)
    (zero : ∀ e, P e → Bound z e 0) :
    Bound g (follow d w) (n + w.countP charge) := by
  induction w generalizing d n with
  | nil => exact h
  | cons a w ih =>
    rw [follow,List.countP_cons,Nat.add_comm (w.countP charge),← Nat.add_assoc]
    exact ih (one_step rule h (zero d ok.1) a) ok.2

theorem growth {g : Group} {charge : Cmd → Bool}
    (rule : Exits g noneHere charge) (h : Bound g d n) (w : Word) :
    Bound g (follow d w) (n + w.countP charge) := by
  have ok : ∀ e, During (fun _ => True) e w := by
    induction w with
    | nil => exact fun _ => True.intro
    | cons a w ih => exact fun _ => ⟨True.intro,ih _⟩
  exact charged rule h (ok d) (by simp [Bound,noneHere])

theorem any_high (win : Full K (follow d w)) : ∃ i, K ≤ d i := by
  induction w generalizing d with
  | nil => exact ⟨0,win 0⟩
  | cons a w ih =>
    obtain ⟨i,le⟩ := ih win
    exact ⟨step i a,Nat.le_trans le (Nat.min_le_right _ _)⟩

theorem exits_high (win : Full K (follow d w)) : ∃ i, i ≠ 2 ∧ K ≤ d i := by
  induction w generalizing d with
  | nil => exact ⟨0,by decide,win 0⟩
  | cons a w ih =>
    obtain ⟨i,ne,le⟩ := ih win
    have law : ∀ i c, i ≠ 2 → step i c ≠ 2 := by decide
    exact ⟨step i a,law _ _ ne,Nat.le_trans le (Nat.min_le_right _ _)⟩

def letter (c a : Cmd) := decide (a = c)
def hits (w : Word) (c : Cmd) := w.countP (letter c)
def extra (a : Cmd) := decide (a = 1 ∨ a = 2 ∨ a = 3)

theorem six (w : Word) :
    w.length = hits w 0 + hits w 1 + hits w 2 + hits w 3 + hits w 4 + hits w 5 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have e : ∀ a : Cmd, (if letter 0 a then 1 else 0) + (if letter 1 a then 1 else 0) + (if letter 2 a then 1 else 0) + (if letter 3 a then 1 else 0) + (if letter 4 a then 1 else 0) + (if letter 5 a then 1 else 0) = 1 := by decide
    have := e c
    simp only [hits,List.countP_cons,List.length_cons] at ih ⊢
    omega

theorem extra_count (w : Word) : w.countP extra = hits w 1 + hits w 2 + hits w 3 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have e : ∀ a : Cmd, (if extra a then 1 else 0) =
      (if letter 1 a then 1 else 0) + (if letter 2 a then 1 else 0) + (if letter 3 a then 1 else 0) := by decide
    have := e c
    simp only [hits,List.countP_cons] at ih ⊢
    omega

/-! First forced cut. Before the first positive value at chamber 1,
all of D stays at zero and the two implications track 9 and 10. -/

def Early (d : Levels) := Bound D d 0 ∧
    (0 < d 5 → d 9 = 0) ∧ (0 < d 6 → d 9 = 0 ∧ d 10 = 0)

theorem seed_zero {g : Group} (e : g 10 = false) : Bound g (seed K) 0 := by
  intro i h
  have ne : i ≠ 10 := by intro eq; rw [eq,e] at h; contradiction
  simp [seed,ne]

theorem early_seed (K : Nat) : Early (seed K) := by
  refine ⟨seed_zero (by decide),?_,?_⟩ <;> simp [seed] <;> decide

theorem D_rule : ∀ i c, D i = true → (i = 1 ∧ c = 0) ∨ D (step i c) = true := by
  decide

theorem commands (a : Cmd) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by revert a; decide

theorem early_next (h : Early d) (off : pull d a 1 = 0) : Early (pull d a) := by
  refine ⟨?_,?_⟩
  · intro i mem
    rcases D_rule i a mem with ⟨rfl,_⟩|inside
    · exact Nat.le_of_eq off
    exact Nat.le_trans (Nat.min_le_right _ _) (h.1 _ inside)
  have b0 := h.1 0 (by decide)
  have b1 := h.1 1 (by decide)
  have b8 := h.1 8 (by decide)
  have b11 := h.1 11 (by decide)
  obtain ⟨_,e,f⟩ := h
  rcases commands a with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [pull,step,row] <;> omega

theorem activation (h : Early d) (lost : ¬ Early (pull d a)) :
    a=0 ∧ 0 < d 6 ∧ d 10 = 0 ∧ Bound E (pull d a) 0 ∧
    (∀ i, pull d a i ≤ d 6) := by
  have on : 0 < pull d a 1 := Nat.pos_of_ne_zero (fun off => lost (early_next h off))
  rcases D_rule 1 a (by decide) with ⟨_,rfl⟩|inside
  · have pos : 0 < d 6 := Nat.lt_of_lt_of_le on (Nat.min_le_right _ _)
    obtain ⟨z9,z10⟩ := h.2.2 pos
    have out : Bound E (pull d 0) 0 := by
      have law : ∀ i, E i = true → D (step i 0) = true ∨ step i 0 = 9 ∨ step i 0 = 10 := by decide
      intro i mem
      apply Nat.le_trans (Nat.min_le_right _ _)
      rcases law i mem with y|y|y
      · exact h.1 _ y
      · rw [y,z9]; exact Nat.le_refl _
      rw [y,z10]; exact Nat.le_refl _
    refine ⟨rfl,pos,z10,out,?_⟩
    have cover : ∀ i, E i = true ∨ D (step i 0) = true ∨ step i 0 = 6 := by decide
    intro i
    rcases cover i with y|y|y
    · exact Nat.le_trans (out _ y) (Nat.zero_le _)
    · exact Nat.le_trans (Nat.le_trans (Nat.min_le_right _ _) (h.1 _ y)) (Nat.zero_le _)
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_eq (congrArg d y))
  exact (Nat.not_lt_of_ge (h.1 _ inside) (Nat.lt_of_lt_of_le on (Nat.min_le_right _ _))).elim

theorem early_bill (before : During Early (seed K) u) (high : K ≤ follow (seed K) u 6)
    (g : Group) (c : Cmd) (e : g 10 = false) (f : g 6 = true) (law : Exits g D (letter c)) :
    K ≤ hits u c := by
  have h := charged law (seed_zero e) before (fun _ h => h.1) 6 f
  rw [Nat.zero_add] at h
  exact Nat.le_trans high h

theorem first_cost (before : During Early (seed K) u) (high : K ≤ follow (seed K) u 6) :
    4*K ≤ u.length := by
  have charge := early_bill before high
  have z := charge (region [5,6,7,9]) 4 (by decide) (by decide) (by unfold Exits; decide)
  have x := charge (region [5,6,7]) 0 (by decide) (by decide) (by unfold Exits; decide)
  have y := charge (region [5,6]) 2 (by decide) (by decide) (by unfold Exits; decide)
  have neg := charge (region [6]) 5 (by decide) (by decide) (by unfold Exits; decide)
  have := six u
  omega

/-! Second cut. The first full value on E is earned by Z.
Applying z earlier would put every chamber other than 2 below K
forever, since no other chamber can be sent to 2. -/

def Waiting (K : Nat) (d : Levels) := Bound E d (K-1) ∧ d 10 = 0

theorem trigger (pos : 0 < K) (h : Waiting K d) (lost : ¬ Waiting K (pull d a))
    (win : Full K (follow (pull d a) w)) :
    a = 4 ∧ Bound (region [9,10]) (pull d a) 0 ∧ ¬ Bound E (pull d a) (K-1) := by
  have no : a ≠ 5 := by
    intro eq
    subst a
    obtain ⟨i,ne,hi⟩ := exits_high win
    have law : ∀ i, i ≠ 2 → E (step i 5) = true := by decide
    have le := Nat.le_trans (Nat.min_le_right (d i+1) _) (h.1 _ (law i ne))
    unfold pull at hi
    omega
  have e : step 10 a = 10 := (show ∀ c, c ≠ 5 → step 10 c = 10 by decide) a no
  have zero : pull d a 10 = 0 := by rw [pull,e,h.2]; rfl
  have high : ¬ Bound E (pull d a) (K-1) := fun q => lost ⟨q,zero⟩
  have isZ : a = 4 := by
    apply Classical.byContradiction
    intro different
    have rule : Exits E noneHere (letter 4) := by unfold Exits; decide
    have same := one_step rule h.1 (by simp [Bound,noneHere]) a
    simp [letter,different] at same
    exact high same
  subst a
  refine ⟨rfl,?_,high⟩
  intro i mem
  have eq := (show ∀ i, region [9,10] i = true → step i 4 = 10 by decide) i mem
  rw [pull,eq,h.2,Nat.min_zero]
  exact Nat.le_refl _

def rise8 (a : Cmd) := decide (a = 1 ∨ a = 2)

theorem charges (b c : Word) (pos : 0 < K) (init : Bound E d 0)
    (init34 : Bound (region [3,4]) d 0) (cut : ¬ Bound E (follow d b) (K-1))
    (blank : Bound (region [9,10]) (follow d b) 0)
    (win : Full K (follow (follow d b) c)) :
    7*K ≤ 2*(hits (b++c) 1 + hits (b++c) 2 + hits (b++c) 3 + hits (b++c) 4) := by
  have bz : K ≤ hits b 4 := by
    have g : Exits E noneHere (letter 4) := by unfold Exits; decide
    have h := growth g init b
    rw [Nat.zero_add] at h
    by_cases enough : K ≤ hits b 4
    · exact enough
    unfold hits at enough
    exact (cut (fun i hi => Nat.le_trans (h i hi) (by omega))).elim
  have bycz : K ≤ hits b 3 + hits c 4 := by
    have g : Exits (region [3,4]) noneHere (letter 3) := by unfold Exits; decide
    have h := growth g init34 b
    rw [Nat.zero_add] at h
    have three : Bound (region [3]) (follow d b) (hits b 3) := by
      intro i mem
      exact h i ((show ∀ i, region [3] i = true → region [3,4] i = true by decide) i mem)
    have f : Exits (region [3]) noneHere (letter 4) := by unfold Exits; decide
    exact Nat.le_trans (win 3) (growth f three c 3 (by decide))
  have q : K ≤ c.countP extra := by
    have f : Exits (region [9,10]) noneHere extra := by unfold Exits; decide
    have h := growth f blank c 9 (by decide)
    rw [Nat.zero_add] at h
    exact Nat.le_trans (win 9) h
  have initPair : Bound (region [8,11]) d 0 :=
    fun i mem => init i ((show ∀ i, region [8,11] i = true → E i = true by decide) i mem)
  have limit : Bound (region [8,11]) (follow d b) (hits b 1) := by
    have f : Exits (region [8,11]) noneHere (letter 1) := by unfold Exits; decide
    simpa only [hits,Nat.zero_add] using growth f initPair b
  have two : K ≤ hits b 1 + c.countP rise8 := by
    have g : Exits (region [8]) noneHere rise8 := by unfold Exits rise8; decide
    have j : Bound (region [8]) (follow d b) (hits b 1) :=
      fun i mem => limit i ((show ∀ i, region [8] i = true → region [8,11] i = true by decide) i mem)
    exact Nat.le_trans (win 8) (growth g j c 8 (by decide))
  have one : K ≤ hits b 1 + hits c 3 := by
    have g : Exits (region [11]) noneHere (letter 3) := by unfold Exits; decide
    have j : Bound (region [11]) (follow d b) (hits b 1) :=
      fun i mem => limit i ((show ∀ i, region [11] i = true → region [8,11] i = true by decide) i mem)
    exact Nat.le_trans (win 11) (growth g j c 11 (by decide))
  have tally : ∀ v : Word, v.countP rise8 = hits v 1 + hits v 2 := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih =>
      have e : ∀ a : Cmd, (if rise8 a then 1 else 0) =
          (if letter 1 a then 1 else 0) + (if letter 2 a then 1 else 0) := by unfold rise8; decide
      have := e a
      simp only [hits,List.countP_cons] at ih ⊢
      omega
  rw [extra_count] at q
  rw [tally] at two
  simp only [hits,List.countP_append] at bz bycz q two one ⊢
  omega

theorem suffix_bill (pos : 0 < K) (init : Bound E d 0)
    (init34 : Bound (region [3,4]) d 0) (win : Full K (follow d w)) :
    7*K ≤ 2*(hits w 1 + hits w 2 + hits w 3 + hits w 4) := by
  have start : Waiting K d :=
    ⟨fun i hi => Nat.le_trans (init i hi) (Nat.zero_le _),Nat.eq_zero_of_le_zero (init 10 (by decide))⟩
  have lost : ¬ Waiting K (follow d w) := by
    intro h
    have := h.1 0 (by decide)
    have := win 0
    omega
  obtain ⟨u,a,v,rfl,before,off⟩ := first_exit _ start lost
  rw [follow_append,follow] at win
  obtain ⟨_,blank,full⟩ := trigger pos (ending before) off win
  rw [show u ++ a::v = (u ++ [a]) ++ v by simp]
  apply charges _ _ pos init init34
  · rw [follow_append]; exact full
  · rw [follow_append]; exact blank
  rw [follow_append]; exact win

theorem after_activation (pos : 0 < K) (d0 : Bound D d 0) (blank : d 10 = 0)
    (init : Bound E (pull d 0) 0) (win : Full K (follow (pull d 0) w)) :
    11*K ≤ 2*(0::w).length := by
  have common : K ≤ hits (0::w) 0 := by
    have law : Exits D noneHere (letter 0) := by unfold Exits; decide
    have h := growth law d0 (0::w) 1 (by decide)
    rw [Nat.zero_add] at h
    exact Nat.le_trans (win 1) h
  have neg : K ≤ hits (0::w) 5 := by
    have z : Bound (region [10]) d 0 := by
      intro i mem
      have e := (show ∀ i, region [10] i = true → i = 10 by decide) i mem
      exact Nat.le_of_eq (e.symm ▸ blank)
    have law : Exits (region [10]) noneHere (letter 5) := by unfold Exits; decide
    have h := growth law z (0::w) 10 (by decide)
    rw [Nat.zero_add] at h
    exact Nat.le_trans (win 10) h
  have init34 : Bound (region [3,4]) (pull d 0) 0 := by
    intro i mem
    have law : ∀ i, region [3,4] i = true → D (step i 0) = true := by decide
    exact Nat.le_trans (Nat.min_le_right _ _) (d0 _ (law i mem))
  have bill := suffix_bill pos init init34 win
  have size := six w
  rw [hits,List.countP_cons] at common neg
  change K ≤ hits w 0 + 1 at common
  change K ≤ hits w 5 + 0 at neg
  rw [List.length_cons]
  omega

theorem forced (pos : 0 < K) (win : Full K (follow (seed K) w)) :
    19*K ≤ 2*w.length := by
  have lost : ¬ Early (follow (seed K) w) := by
    intro h
    have := h.1 1 (by decide)
    have := win 1
    omega
  obtain ⟨u,a,v,rfl,before,off⟩ := first_exit _ (early_seed K) lost
  have seen := ending before
  obtain ⟨rfl,_,blank,init,only⟩ := activation seen off
  rw [follow_append,follow] at win
  obtain ⟨i,hi⟩ := any_high win
  have left := first_cost before (Nat.le_trans hi (only i))
  have right := after_activation pos seen.1 blank init win
  rw [List.length_append]
  omega

theorem lower (win : Robust step start goal k w) : 19*(k+1) ≤ 2*w.length := by
  have h := forced (Nat.succ_pos _) ((robust_iff k w).mp win)
  rwa [List.length_reverse] at h

end BeaconRate

/-!
Constructing scripts. Work in backward order and reverse once, at the
end. A block of n identical commands increments the omission allowance by
n up to the old value at the commanded endpoint.
-/
namespace BeaconRate

open BlindTilt

variable {k K h s n : Nat}

def raiseBy (d : Levels) (a : Cmd) (n : Nat) (i : Cell) :=
  min (d i + n) (d (step i a))

theorem idempotent : ∀ i a, step (step i a) a = step i a := by decide

theorem many (pos : 0 < n) (a : Cmd) (d : Levels) :
    follow d (List.replicate n a) = raiseBy d a n := by
  induction n generalizing d with
  | zero => contradiction
  | succ n ih =>
    rw [List.replicate_succ,follow]
    cases n with
    | zero => rfl
    | succ n =>
      rw [ih (Nat.succ_pos _)]
      funext i
      simp only [raiseBy,pull,idempotent]
      omega

theorem levels {a b : Levels}
    (h0 : a 0 = b 0)
    (h1 : a 1 = b 1)
    (h2 : a 2 = b 2)
    (h3 : a 3 = b 3)
    (h4 : a 4 = b 4)
    (h5 : a 5 = b 5)
    (h6 : a 6 = b 6)
    (h7 : a 7 = b 7)
    (h8 : a 8 = b 8)
    (h9 : a 9 = b 9)
    (h10 : a 10 = b 10)
    (h11 : a 11 = b 11) :
    a = b := by
  apply funext
  simp [Fin.forall_fin_succ]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,fun i => Fin.elim0 i⟩

def core (K : Nat) : Levels := row 0 K 0 0 0 0 K 0 0 0 0 0

def setup (K : Nat) : Word :=
  List.replicate K 4 ++ List.replicate K 0 ++ List.replicate K 2 ++
  List.replicate K 5 ++ List.replicate K 0

theorem setup_eq (pos : 0 < K) : follow (seed K) (setup K) = core K := by
  simp only [setup,follow_append,many pos]
  apply levels <;> simp [raiseBy,row,core,step,seed] <;> omega

def progress (K h i : Nat) : Levels :=
  row i K (h+i) i (h+i) i K i i (min i 2) 0 i

def rounds : Nat → Word
  | 0 => []
  | n+1 => rounds n ++ [4,1,3]

theorem before_rounds (pos : 0 < h) (ok : h ≤ K) :
    follow (core K) (List.replicate h 3) = progress K h 0 := by
  rw [many pos]
  apply levels <;> simp [raiseBy,step,row,progress,core] <;> omega

theorem one_round (pos : 0 < h) (le : h+n+1 ≤ K) :
    follow (progress K h n) [4,1,3] = progress K h (n+1) := by
  apply levels <;> simp [follow,pull,step,row,progress] <;> omega

theorem through_rounds (pos : 0 < h) (le : h+n ≤ K) :
    follow (progress K h 0) (rounds n) = progress K h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,follow_append,ih (by omega)]
    exact one_round pos (by omega)

def lastZ (K s : Nat) : Levels := row K K K K K K K s s 0 0 s
def lastX (K s : Nat) : Levels := row K K K K K K K s K s 0 s
def lastY (K : Nat) : Levels := row K K K K K K K K K K 0 K

theorem fillZ (eq : h+s = K) (pos : 0 < h) :
    follow (progress K h s) (List.replicate h 4) = lastZ K s := by
  rw [many pos]
  apply levels <;> simp [raiseBy,step,row,progress,lastZ] <;> omega

theorem fillX (eq : h+s = K) (pos : 0 < h) (le : s ≤ h) :
    follow (lastZ K s) (List.replicate h 1) = lastX K s := by
  rw [many pos]
  apply levels <;> simp [raiseBy,step,row,lastZ,lastX] <;> omega

theorem fillY (eq : h+s = K) (pos : 0 < h) :
    follow (lastX K s) (List.replicate h 3) = lastY K := by
  rw [many pos]
  apply levels <;> simp [raiseBy,step,row,lastX,lastY] <;> omega

theorem finishZ (pos : 0 < K) :
    follow (lastY K) (List.replicate K 5) = fun _ => K := by
  rw [many pos]
  apply levels <;> simp [raiseBy,step,row,lastY] <;> omega

/-- K=k+1, h=ceil(K/2), s=floor(K/2). -/
def updates (K h s : Nat) : Word :=
  setup K ++ List.replicate h 3 ++ rounds s ++ List.replicate h 4 ++
    List.replicate h 1 ++ List.replicate h 3 ++ List.replicate K 5

theorem fills (eq : h+s = K) (le : s ≤ h) (pos : 0 < h) :
    follow (seed K) (updates K h s) = fun _ => K := by
  have hk : 0 < K := by omega
  simp only [updates,follow_append,setup_eq hk,before_rounds pos (by omega : h ≤ K),
    through_rounds pos (Nat.le_of_eq eq),fillZ eq pos,fillX eq pos le,fillY eq pos,finishZ hk]

def script (k : Nat) := (updates (k+1) ((k+2)/2) ((k+1)/2)).reverse

theorem round_length (n : Nat) : (rounds n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,List.length_append,ih,Nat.mul_succ]
    rfl

theorem script_length (k : Nat) : (script k).length = (19*(k+1)+1)/2 := by
  simp only [script,updates,setup,List.length_reverse,List.length_append,List.length_replicate,
    round_length]
  by_cases even : k%2 = 0 <;> omega

theorem split_budget (k : Nat) : (k+2)/2 + (k+1)/2 = k+1 := by
  by_cases even : k%2 = 0 <;> omega

theorem script_works (k : Nat) : Robust step start goal k (script k) := by
  rw [robust_iff,script,List.reverse_reverse,fills (split_budget k) (by omega) (by omega)]
  exact fun _ => Nat.le_refl _

theorem optimal (k : Nat) :
    Shortest step start goal k (script k) ∧
    (script k).length = 9*(k+1) + (k+2)/2 := by
  refine ⟨⟨script_works k,?_⟩,?_⟩
  · intro w h
    have := lower h
    rw [script_length]
    omega
  rw [script_length]
  by_cases even : k%2 = 0 <;> omega

/-- Exact feasibility for a maximum scheduled length, for all k. -/
theorem budget_iff (k n : Nat) :
    (∃ w : Word, w.length ≤ n ∧ Robust step start goal k w) ↔ 19*(k+1) ≤ 2*n := by
  constructor
  · rintro ⟨w,len,works⟩
    have := lower works
    omega
  exact fun h => ⟨script k,by rw [script_length]; omega,script_works k⟩

/-! Check the table against the open voxels rather than assuming that
a manually transcribed endpoint is correct. Flatten (x,y,z) as x+3y+9z.
At most two unit steps fit along any axis of this 3 by 3 by 2 board. -/

def index (i : Cell) := row 0 9 12 6 15 1 10 4 2 5 14 8 i

def openVoxel (n : Nat) :=
  decide (n ∈ [0,1,2,4,5,6,8,9,10,12,14,15])

def adjacent (a : Cmd) (n : Nat) : Nat :=
  let next := match a.val with
    | 0 => if n%3 < 2 then n+1 else n
    | 1 => if n%3 > 0 then n-1 else n
    | 2 => if n/3%3 < 2 then n+3 else n
    | 3 => if n/3%3 > 0 then n-3 else n
    | 4 => if n/9 < 1 then n+9 else n
    | _ => if n/9 > 0 then n-9 else n
  if openVoxel next then next else n

theorem board :
    (∀ i, index i < 18 ∧ openVoxel (index i) = true) ∧
    (∀ i j, index i = index j → i = j) ∧
    (∀ n : Fin 18, openVoxel n.val = true → ∃ i, index i = n.val) ∧
    (∀ i, goal i ↔ index i = 14) := by
  refine ⟨by decide,by decide,?_,by unfold goal; decide⟩
  have h : ∀ n : Fin 18, openVoxel n.val = true → ¬ ∀ i, index i ≠ n.val := by decide
  intro n ok
  exact Classical.byContradiction fun miss => h n ok fun i e => miss ⟨i,e⟩

theorem endpoints :
    ∀ i a, index (step i a) = adjacent a (adjacent a (index i)) ∧
      adjacent a (index (step i a)) = index (step i a) := by decide

end BeaconRate
